"""Prefix-Cache-safe context budget manager and gzip-backed session archive.

Prevents the 178KB prompt bloat and 25% cache-hit collapse observed in PathWeaver Wave-1 runs:
- Keeps system prefix strictly frozen turn-to-turn.
- Archives large tool outputs to `.json.gz` with compact inline summaries + recovery pointers.
- Compresses older conversation windows via the cheap `archival` slot (with deterministic fallback)
  into `context_summaries.jsonl` once token pressure crosses threshold.
- Provides `query_session_records` for exact raw recall of archived tool events and messages.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
import gzip
import hashlib
import json
from pathlib import Path
from typing import Any

from pathweaver.research.autonomous.research_log import utc_now


def estimate_tokens(text: str) -> int:
    raw = str(text or "")
    if not raw:
        return 0
    if raw.isascii():
        return len(raw) // 3 + 4
    ascii_cnt = sum(1 for ch in raw if ord(ch) < 128)
    non_ascii = len(raw) - ascii_cnt
    return ascii_cnt // 3 + (non_ascii * 6) // 5 + 4


def estimate_messages_tokens(messages: Sequence[Mapping[str, Any]]) -> int:
    total = 32
    for msg in messages:
        total += estimate_tokens(str(msg.get("content") or "")) + 12
        for tc in msg.get("tool_calls") or ():
            fn = tc.get("function") or {}
            total += estimate_tokens(str(fn.get("name") or "")) + estimate_tokens(str(fn.get("arguments") or "")) + 12
    return total


def estimate_tool_schema_tokens(tool_schemas: Sequence[Mapping[str, Any]]) -> int:
    if not tool_schemas:
        return 0
    return estimate_tokens(json.dumps(list(tool_schemas), ensure_ascii=False))


class SessionArchive:
    """Durable append-only session store with gzip archival for large tool payloads."""

    def __init__(self, project_dir: str | Path, session_id: str) -> None:
        self.project_dir = Path(project_dir).resolve()
        self.session_id = str(session_id)
        self.session_dir = self.project_dir / "sessions" / self.session_id
        self.tool_archive_dir = self.session_dir / "tool_events"
        self.messages_path = self.session_dir / "messages.jsonl"
        self.tool_events_path = self.session_dir / "tool_events.jsonl"
        self.summaries_path = self.session_dir / "context_summaries.jsonl"
        self.session_dir.mkdir(parents=True, exist_ok=True)
        self.tool_archive_dir.mkdir(parents=True, exist_ok=True)

    def append_message(self, message: Mapping[str, Any]) -> None:
        row = {"created_at": utc_now(), **dict(message)}
        with self.messages_path.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(json.dumps(row, ensure_ascii=False) + "\n")

    def load_messages(self) -> list[dict[str, Any]]:
        if not self.messages_path.is_file():
            return []
        rows: list[dict[str, Any]] = []
        for line in self.messages_path.read_text(encoding="utf-8", errors="replace").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                rows.append(obj)
        return rows

    def record_tool_event(
        self,
        *,
        tool_name: str,
        arguments: Mapping[str, Any],
        result: Any,
        max_inline_chars: int = 2400,
    ) -> dict[str, Any]:
        serialized = json.dumps(result, ensure_ascii=False, indent=2) if not isinstance(result, str) else result
        event_id = f"ev-{hashlib.sha256(f'{utc_now()}:{tool_name}:{len(serialized)}'.encode('utf-8')).hexdigest()[:12]}"
        archived_rel = ""
        inline_text = serialized
        if len(serialized) > max_inline_chars:
            gz_path = self.tool_archive_dir / f"{event_id}.json.gz"
            with gzip.open(gz_path, "wt", encoding="utf-8") as gz:
                gz.write(serialized)
            archived_rel = f"sessions/{self.session_id}/tool_events/{event_id}.json.gz"
            head = serialized[: max_inline_chars // 2].strip()
            tail = serialized[-(max_inline_chars // 3) :].strip()
            inline_text = (
                f"{head}\n\n... [pruned {len(serialized)} chars; exact archive at `{archived_rel}`; "
                f"call `query_session_records(event_id='{event_id}')` to recover full output] ...\n\n{tail}"
            )
        meta = {
            "event_id": event_id,
            "tool_name": tool_name,
            "arguments": dict(arguments),
            "total_chars": len(serialized),
            "archived_path": archived_rel,
            "preview": serialized[:320],
            "created_at": utc_now(),
        }
        with self.tool_events_path.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(json.dumps(meta, ensure_ascii=False) + "\n")
        return {
            "event_id": event_id,
            "archived_path": archived_rel,
            "inline_text": inline_text,
        }

    def query_records(
        self,
        *,
        query: str = "",
        event_id: str = "",
        limit: int = 5,
        char_budget: int = 4000,
    ) -> list[dict[str, Any]]:
        if event_id:
            gz_path = self.tool_archive_dir / f"{event_id}.json.gz"
            if gz_path.is_file():
                with gzip.open(gz_path, "rt", encoding="utf-8", errors="replace") as gz:
                    text = gz.read()
                return [{
                    "source": "tool_archive",
                    "event_id": event_id,
                    "total_chars": len(text),
                    "content": text[:char_budget],
                    "truncated": len(text) > char_budget,
                }]

        q = str(query or "").strip().lower()
        hits: list[dict[str, Any]] = []
        if self.tool_events_path.is_file():
            for line in reversed(self.tool_events_path.read_text(encoding="utf-8", errors="replace").splitlines()):
                if not line.strip():
                    continue
                try:
                    row = json.loads(line)
                except json.JSONDecodeError:
                    continue
                blob = json.dumps(row, ensure_ascii=False).lower()
                if not q or q in blob:
                    hits.append({"source": "tool_event", **row})
                    if len(hits) >= limit:
                        break
        if len(hits) < limit and self.messages_path.is_file():
            for row in reversed(self.load_messages()):
                content = str(row.get("content") or "")
                if not q or q in content.lower():
                    hits.append({
                        "source": "message",
                        "role": row.get("role"),
                        "created_at": row.get("created_at"),
                        "content": content[:1200],
                    })
                    if len(hits) >= limit:
                        break
        return hits

    def append_context_summary(self, *, covered_count: int, summary_text: str) -> dict[str, Any]:
        row = {
            "covered_count": int(covered_count),
            "summary": str(summary_text).strip(),
            "created_at": utc_now(),
        }
        with self.summaries_path.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(json.dumps(row, ensure_ascii=False) + "\n")
        return row

    def latest_summary(self) -> dict[str, Any] | None:
        if not self.summaries_path.is_file():
            return None
        lines = [ln.strip() for ln in self.summaries_path.read_text(encoding="utf-8", errors="replace").splitlines() if ln.strip()]
        for ln in reversed(lines):
            try:
                obj = json.loads(ln)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict) and obj.get("summary"):
                return obj
        return None


class ContextBudgetManager:
    """Enforces bounded context windows while preserving Prefix Cache stability."""

    def __init__(
        self,
        *,
        max_context_tokens: int = 48000,
        protected_tail_messages: int = 10,
        router: Any = None,
    ) -> None:
        self.max_context_tokens = max(8000, int(max_context_tokens))
        self.protected_tail_messages = max(4, int(protected_tail_messages))
        self.router = router

    def pressure_snapshot(
        self,
        *,
        system_prompt: str,
        messages: Sequence[Mapping[str, Any]],
        tool_schemas: Sequence[Mapping[str, Any]] = (),
    ) -> dict[str, Any]:
        sys_tok = estimate_tokens(system_prompt)
        msg_tok = estimate_messages_tokens(messages)
        tool_tok = estimate_tool_schema_tokens(tool_schemas)
        total = sys_tok + msg_tok + tool_tok
        ratio = round(total / float(self.max_context_tokens), 4)
        return {
            "system_tokens": sys_tok,
            "message_tokens": msg_tok,
            "tool_schema_tokens": tool_tok,
            "estimated_total_tokens": total,
            "threshold_tokens": self.max_context_tokens,
            "pressure_ratio": ratio,
            "needs_compaction": ratio >= 0.75,
        }

    def compact_if_needed(
        self,
        *,
        archive: SessionArchive,
        system_prompt: str,
        messages: Sequence[Mapping[str, Any]],
        tool_schemas: Sequence[Mapping[str, Any]] = (),
    ) -> tuple[list[dict[str, Any]], dict[str, Any]]:
        clean = [self._strip_meta(m) for m in messages]
        snap = self.pressure_snapshot(system_prompt=system_prompt, messages=clean, tool_schemas=tool_schemas)
        if not snap["needs_compaction"] or len(clean) <= self.protected_tail_messages + 2:
            return clean, {**snap, "compacted": False}

        # Step 1: Prune older tool-role messages beyond the protected tail.
        cut = max(1, len(clean) - self.protected_tail_messages)
        # Never split an assistant tool_calls message from its immediate tool outputs.
        while cut < len(clean) and clean[cut].get("role") == "tool":
            cut += 1
        if cut >= len(clean) - 1:
            cut = max(1, len(clean) - self.protected_tail_messages)

        older = clean[:cut]
        tail = clean[cut:]

        # Reuse cached context summary if it already covers this prefix.
        cached = archive.latest_summary()
        if cached is not None and int(cached.get("covered_count", 0)) >= len(older):
            summary_text = str(cached["summary"])
        else:
            summary_text = self._summarize_older(older)
            archive.append_context_summary(covered_count=len(older), summary_text=summary_text)

        compacted_messages: list[dict[str, Any]] = [
            {
                "role": "user",
                "content": (
                    "[COMPRESSED PRIOR SESSION HISTORY — exact records remain queryable via `query_session_records`]\n"
                    f"{summary_text}"
                ),
            },
            *tail,
        ]
        new_snap = self.pressure_snapshot(system_prompt=system_prompt, messages=compacted_messages, tool_schemas=tool_schemas)
        return compacted_messages, {**new_snap, "compacted": True, "compressed_messages": len(older)}

    def _summarize_older(self, older: Sequence[Mapping[str, Any]]) -> str:
        lines: list[str] = []
        for idx, msg in enumerate(older, 1):
            role = str(msg.get("role", "?"))
            content = str(msg.get("content") or "").strip().replace("\n", " ")
            lines.append(f"{idx}. [{role}] {content[:360]}")
        transcript = "\n".join(lines)[:14000]
        if self.router is not None and self.router.is_slot_live("archival"):
            try:
                resp = self.router.generate(
                    slot="archival",
                    system_prompt=(
                        "Compress the prior mathematical research turns into a concise, lossless factual digest. "
                        "Preserve: active problem, verified lemmas/hashes, failed paths/counterexamples, blocked ansatz families, "
                        "exact exponents/numbers, and open next actions. Omit filler prose."
                    ),
                    messages=[{"role": "user", "content": transcript}],
                )
                if resp.text.strip():
                    return resp.text.strip()[:3500]
            except Exception:
                pass
        # Deterministic zero-token fallback summary.
        kept = [ln for ln in lines if any(k in ln.lower() for k in ("verify", "pass", "fail", "counterexample", "exponent", "blocked", "theorem", "lemma", "conclusion"))]
        chosen = kept[-16:] if kept else lines[-12:]
        return "\n".join(chosen)[:3000]

    @staticmethod
    def _strip_meta(msg: Mapping[str, Any]) -> dict[str, Any]:
        out: dict[str, Any] = {"role": str(msg.get("role", "user")), "content": str(msg.get("content") or "")}
        if msg.get("tool_calls"):
            out["tool_calls"] = list(msg["tool_calls"])
        if msg.get("tool_call_id"):
            out["tool_call_id"] = str(msg["tool_call_id"])
        if msg.get("name"):
            out["name"] = str(msg["name"])
        return out
