"""Typed project research log, FTS index, verification digest, and gated global knowledge store.

Pure Python standard library implementation inspired by Moonshine's 7-type research log and
conclusion promotion gate, hardened with PathWeaver's cryptographic claim hashing and ClaimLedger
import bridge.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sqlite3
from typing import Any

from pathweaver.core.contracts import atomic_json, canonical_json, read_json

RESEARCH_LOG_TYPES: tuple[str, ...] = (
    "problem",
    "verified_conclusion",
    "verification",
    "project_result",
    "counterexample",
    "failed_path",
    "research_note",
)

VERIFIED_KNOWLEDGE_TIERS: frozenset[str] = frozenset({
    "l2_pessimistic",
    "l3_lean_verified",
    "machine_checked",
    "formally_verified",
})

_TOKEN_RE = re.compile(r"[A-Za-z0-9_]+|[\u4e00-\u9fff]+")


def utc_now() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def stable_claim_hash(text: str) -> str:
    normalized = " ".join(str(text or "").strip().lower().split())
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()[:24]


def normalize_record_type(raw_type: str) -> str:
    token = str(raw_type or "research_note").strip().lower().replace("-", "_").replace(" ", "_")
    aliases = {
        "lemma": "verified_conclusion",
        "theorem": "verified_conclusion",
        "conclusion": "verified_conclusion",
        "failure": "failed_path",
        "obstruction": "failed_path",
        "dead_end": "failed_path",
        "refutation": "counterexample",
        "note": "research_note",
        "final": "project_result",
        "result": "project_result",
        "review": "verification",
        "audit": "verification",
    }
    resolved = aliases.get(token, token)
    if resolved not in RESEARCH_LOG_TYPES:
        return "research_note"
    return resolved


def _tokenize(text: str) -> list[str]:
    return [m.group(0).lower() for m in _TOKEN_RE.finditer(str(text or ""))]


def _overlap_score(query: str, text: str) -> float:
    q_tokens = set(_tokenize(query))
    if not q_tokens:
        return 0.0
    t_tokens = set(_tokenize(text))
    if not t_tokens:
        return 0.0
    return len(q_tokens & t_tokens) / float(len(q_tokens))


def _best_exact_slice(text: str, query: str, *, char_budget: int = 1600) -> str:
    raw = str(text or "").strip()
    if len(raw) <= char_budget:
        return raw
    q_tokens = _tokenize(query)
    if not q_tokens:
        return raw[:char_budget] + "\n...[truncated]"
    lowered = raw.lower()
    best_pos = 0
    best_hits = -1
    step = max(200, char_budget // 3)
    for start in range(0, max(1, len(raw) - char_budget // 2), step):
        window = lowered[start : start + char_budget]
        hits = sum(1 for tok in q_tokens if tok in window)
        if hits > best_hits:
            best_hits = hits
            best_pos = start
    end = min(len(raw), best_pos + char_budget)
    prefix = "...\n" if best_pos > 0 else ""
    suffix = "\n...[truncated]" if end < len(raw) else ""
    return f"{prefix}{raw[best_pos:end].strip()}{suffix}"


def _append_jsonl(path: Path, row: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8", newline="\n") as handle:
        handle.write(json.dumps(dict(row), ensure_ascii=False, sort_keys=True) + "\n")


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.is_file():
        return []
    rows: list[dict[str, Any]] = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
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


class ResearchLogStore:
    """Project-scoped 7-type research log with auto-rendered Markdown views and SQLite FTS index."""

    def __init__(self, project_dir: str | Path) -> None:
        self.project_dir = Path(project_dir).resolve()
        self.memory_dir = self.project_dir / "memory"
        self.by_type_dir = self.memory_dir / "by_type"
        self.workspace_dir = self.project_dir / "workspace"
        self.log_path = self.memory_dir / "research_log.jsonl"
        self.markdown_path = self.memory_dir / "research_log.md"
        self.index_path = self.memory_dir / "research_log_index.sqlite"
        self.verification_path = self.memory_dir / "verification.jsonl"
        self.ensure_layout()

    def ensure_layout(self) -> None:
        for directory in (
            self.memory_dir,
            self.by_type_dir,
            self.workspace_dir,
            self.workspace_dir / "scripts",
            self.project_dir / "references",
            self.project_dir / "reports",
            self.project_dir / "sessions",
            self.project_dir / "skills",
        ):
            directory.mkdir(parents=True, exist_ok=True)

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.index_path))
        conn.row_factory = sqlite3.Row
        return conn

    def _ensure_schema(self, conn: sqlite3.Connection) -> bool:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS records (
                record_id TEXT PRIMARY KEY,
                record_type TEXT NOT NULL,
                title TEXT NOT NULL,
                summary TEXT NOT NULL,
                content TEXT NOT NULL,
                claim_hash TEXT NOT NULL,
                ansatz_family TEXT NOT NULL,
                verification_tier TEXT NOT NULL,
                created_at TEXT NOT NULL,
                tags_json TEXT NOT NULL,
                source_refs_json TEXT NOT NULL,
                metadata_json TEXT NOT NULL
            )
            """
        )
        fts_ok = False
        try:
            conn.execute(
                """
                CREATE VIRTUAL TABLE IF NOT EXISTS records_fts USING fts5(
                    record_id UNINDEXED,
                    record_type UNINDEXED,
                    title,
                    summary,
                    content,
                    tags
                )
                """
            )
            fts_ok = True
        except sqlite3.OperationalError:
            fts_ok = False
        conn.commit()
        return fts_ok

    def _upsert_index_row(self, conn: sqlite3.Connection, record: Mapping[str, Any], *, fts_ok: bool) -> None:
        rid = str(record["id"])
        tags = [str(t) for t in record.get("tags") or ()]
        source_refs = [str(r) for r in record.get("source_refs") or ()]
        conn.execute(
            """
            INSERT OR REPLACE INTO records (
                record_id, record_type, title, summary, content, claim_hash,
                ansatz_family, verification_tier, created_at, tags_json,
                source_refs_json, metadata_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                rid,
                str(record["type"]),
                str(record["title"]),
                str(record["summary"]),
                str(record["content"]),
                str(record.get("claim_hash", "")),
                str(record.get("ansatz_family", "")),
                str(record.get("verification_tier", "unverified")),
                str(record["created_at"]),
                json.dumps(tags, ensure_ascii=False),
                json.dumps(source_refs, ensure_ascii=False),
                json.dumps(dict(record.get("metadata") or {}), ensure_ascii=False),
            ),
        )
        if fts_ok:
            conn.execute("DELETE FROM records_fts WHERE record_id = ?", (rid,))
            conn.execute(
                """
                INSERT INTO records_fts (record_id, record_type, title, summary, content, tags)
                VALUES (?, ?, ?, ?, ?, ?)
                """,
                (
                    rid,
                    str(record["type"]),
                    str(record["title"]),
                    str(record["summary"]),
                    str(record["content"]),
                    " ".join(tags),
                ),
            )

    def append(
        self,
        *,
        record_type: str,
        title: str,
        summary: str,
        content: str = "",
        tags: Sequence[str] = (),
        source_refs: Sequence[str] = (),
        ansatz_family: str = "",
        verification_tier: str = "unverified",
        metadata: Mapping[str, Any] | None = None,
        record_id: str | None = None,
        rebuild_views: bool = True,
    ) -> dict[str, Any]:
        rtype = normalize_record_type(record_type)
        clean_title = str(title or "(untitled)").strip()
        clean_summary = str(summary or "").strip()
        clean_content = str(content or clean_summary).strip()
        claim_hash = stable_claim_hash(f"{clean_title}\n{clean_content}")
        created_at = utc_now()
        rid = record_id or f"{rtype[:4]}-{hashlib.sha256(f'{created_at}:{claim_hash}:{clean_title}'.encode('utf-8')).hexdigest()[:12]}"
        record: dict[str, Any] = {
            "id": rid,
            "type": rtype,
            "title": clean_title,
            "summary": clean_summary,
            "content": clean_content,
            "claim_hash": claim_hash,
            "ansatz_family": str(ansatz_family or "").strip(),
            "verification_tier": str(verification_tier or "unverified").strip(),
            "tags": [str(t).strip() for t in tags if str(t).strip()],
            "source_refs": [str(r).strip() for r in source_refs if str(r).strip()],
            "metadata": dict(metadata or {}),
            "created_at": created_at,
        }
        _append_jsonl(self.log_path, record)
        with self._connect() as conn:
            fts_ok = self._ensure_schema(conn)
            self._upsert_index_row(conn, record, fts_ok=fts_ok)
            conn.commit()
        if rebuild_views:
            self.rebuild_markdown_views()
        return record

    def records(self, *, types: Sequence[str] | None = None) -> list[dict[str, Any]]:
        rows = _read_jsonl(self.log_path)
        if not types:
            return rows
        allowed = {normalize_record_type(t) for t in types}
        return [row for row in rows if row.get("type") in allowed]

    def counts_by_type(self) -> dict[str, int]:
        counts = {t: 0 for t in RESEARCH_LOG_TYPES}
        for row in self.records():
            rtype = normalize_record_type(str(row.get("type", "research_note")))
            counts[rtype] = counts.get(rtype, 0) + 1
        return counts

    def append_verification_digest(
        self,
        *,
        claim: str,
        proof: str,
        tier: str,
        scope: str,
        passed: bool,
        summary: str,
        details: Mapping[str, Any] | None = None,
    ) -> dict[str, Any]:
        entry = {
            "claim_hash": stable_claim_hash(claim),
            "proof_hash": stable_claim_hash(proof),
            "verification_key": stable_claim_hash(f"{claim}\n---\n{proof}\n---\n{tier}\n---\n{scope}"),
            "tier": str(tier),
            "scope": str(scope),
            "passed": bool(passed),
            "summary": str(summary or "")[:600],
            "details": dict(details or {}),
            "created_at": utc_now(),
        }
        _append_jsonl(self.verification_path, entry)
        return entry

    def verification_digests(self) -> list[dict[str, Any]]:
        return _read_jsonl(self.verification_path)

    def find_cached_verification(
        self,
        *,
        claim: str,
        proof: str,
        tier: str,
        scope: str | None = None,
    ) -> dict[str, Any] | None:
        c_hash = stable_claim_hash(claim)
        p_hash = stable_claim_hash(proof)
        for item in reversed(self.verification_digests()):
            if item.get("claim_hash") != c_hash or item.get("proof_hash") != p_hash:
                continue
            if item.get("tier") != tier:
                continue
            if scope is not None and item.get("scope") != scope:
                continue
            if item.get("passed"):
                return item
        return None

    def verified_claim_hashes(self) -> set[str]:
        return {
            str(item["claim_hash"])
            for item in self.verification_digests()
            if item.get("passed") and item.get("claim_hash")
        }

    def rebuild_index(self) -> int:
        rows = self.records()
        with self._connect() as conn:
            fts_ok = self._ensure_schema(conn)
            conn.execute("DELETE FROM records")
            if fts_ok:
                conn.execute("DELETE FROM records_fts")
            for row in rows:
                self._upsert_index_row(conn, row, fts_ok=fts_ok)
            conn.commit()
        return len(rows)

    def rebuild_markdown_views(self) -> None:
        rows = self.records()
        grouped: dict[str, list[dict[str, Any]]] = {t: [] for t in RESEARCH_LOG_TYPES}
        for row in rows:
            rtype = normalize_record_type(str(row.get("type", "research_note")))
            grouped.setdefault(rtype, []).append(row)

        def _render_entry(item: Mapping[str, Any]) -> str:
            meta_bits = [f"id=`{item.get('id')}`", f"tier=`{item.get('verification_tier', 'unverified')}`"]
            if item.get("ansatz_family"):
                meta_bits.append(f"family=`{item['ansatz_family']}`")
            if item.get("created_at"):
                meta_bits.append(str(item["created_at"]))
            lines = [
                f"### [{item.get('type')}] {item.get('title')}",
                f"_{' · '.join(meta_bits)}_",
                "",
                str(item.get("summary") or "").strip(),
            ]
            content = str(item.get("content") or "").strip()
            if content and content != str(item.get("summary") or "").strip():
                lines.extend(["", content[:2400]])
            refs = list(item.get("source_refs") or ())
            if refs:
                lines.extend(["", "Sources: " + ", ".join(f"`{r}`" for r in refs[:6])])
            lines.append("")
            return "\n".join(lines)

        main_lines = ["# Project Research Log", "", f"Total records: {len(rows)}", ""]
        for item in rows[-60:]:
            main_lines.append(_render_entry(item))
        self.markdown_path.write_text("\n".join(main_lines).strip() + "\n", encoding="utf-8", newline="\n")

        for rtype, items in grouped.items():
            lines = [f"# Research Log: `{rtype}`", "", f"Count: {len(items)}", ""]
            for item in items:
                lines.append(_render_entry(item))
            (self.by_type_dir / f"{rtype}.md").write_text(
                "\n".join(lines).strip() + "\n", encoding="utf-8", newline="\n"
            )

        # Keep workspace/blueprint_verified.md synchronized with verified conclusions only.
        verified_items = [
            item
            for item in grouped.get("verified_conclusion", ())
            if item.get("verification_tier") in VERIFIED_KNOWLEDGE_TIERS
        ]
        bp_lines = [
            "# Verified Blueprint Conclusions",
            "",
            "Only conclusions backed by L2 pessimistic verification, machine-checked certificates, or Lean 4 proofs appear here.",
            "",
        ]
        for item in verified_items:
            bp_lines.append(_render_entry(item))
        (self.workspace_dir / "blueprint_verified.md").write_text(
            "\n".join(bp_lines).strip() + "\n", encoding="utf-8", newline="\n"
        )

    def search(
        self,
        *,
        query: str,
        types: Sequence[str] | None = None,
        limit: int = 5,
        char_budget: int = 1600,
    ) -> list[dict[str, Any]]:
        allowed_types = [normalize_record_type(t) for t in (types or ())]
        if not self.index_path.is_file():
            self.rebuild_index()
        results: list[dict[str, Any]] = []
        with self._connect() as conn:
            fts_ok = self._ensure_schema(conn)
            q_tokens = _tokenize(query)
            used_fts = False
            if fts_ok and q_tokens:
                fts_expr = " OR ".join(f'"{tok}"' for tok in q_tokens[:12])
                sql = """
                    SELECT r.*, bm25(records_fts) AS rank_score
                    FROM records_fts
                    JOIN records r ON r.record_id = records_fts.record_id
                    WHERE records_fts MATCH ?
                """
                params: list[Any] = [fts_expr]
                if allowed_types:
                    placeholders = ",".join("?" for _ in allowed_types)
                    sql += f" AND r.record_type IN ({placeholders})"
                    params.extend(allowed_types)
                sql += " ORDER BY rank_score LIMIT ?"
                params.append(max(1, int(limit)))
                try:
                    rows = conn.execute(sql, params).fetchall()
                    used_fts = True
                    for row in rows:
                        results.append(self._format_search_row(row, query=query, score=abs(float(row["rank_score"])), char_budget=char_budget))
                except sqlite3.OperationalError:
                    used_fts = False

            if not used_fts or not results:
                sql = "SELECT * FROM records"
                params = []
                if allowed_types:
                    placeholders = ",".join("?" for _ in allowed_types)
                    sql += f" WHERE record_type IN ({placeholders})"
                    params.extend(allowed_types)
                rows = conn.execute(sql, params).fetchall()
                scored: list[tuple[float, sqlite3.Row]] = []
                for row in rows:
                    blob = f"{row['title']}\n{row['summary']}\n{row['content']}\n{row['tags_json']}"
                    score = _overlap_score(query, blob) if query.strip() else 0.1
                    if score > 0 or not query.strip():
                        scored.append((score, row))
                scored.sort(key=lambda pair: (pair[0], str(pair[1]["created_at"])), reverse=True)
                for score, row in scored[: max(1, int(limit))]:
                    results.append(self._format_search_row(row, query=query, score=score, char_budget=char_budget))
        return results

    def _format_search_row(
        self,
        row: sqlite3.Row,
        *,
        query: str,
        score: float,
        char_budget: int,
    ) -> dict[str, Any]:
        return {
            "id": row["record_id"],
            "type": row["record_type"],
            "title": row["title"],
            "summary": row["summary"],
            "slice": _best_exact_slice(row["content"], query, char_budget=char_budget),
            "claim_hash": row["claim_hash"],
            "ansatz_family": row["ansatz_family"],
            "verification_tier": row["verification_tier"],
            "tags": json.loads(row["tags_json"]),
            "source_refs": json.loads(row["source_refs_json"]),
            "created_at": row["created_at"],
            "score": round(float(score), 4),
        }

    def import_claim_ledger(self, claims_json_path: str | Path, *, root_dir: str | Path | None = None) -> dict[str, int]:
        """Migrate an existing PathWeaver ClaimLedger bundle into typed research_log records."""
        from pathweaver.research.claims import ClaimLedger

        bundle_path = Path(claims_json_path).resolve()
        bundle = read_json(bundle_path)
        root = Path(root_dir).resolve() if root_dir is not None else bundle_path.parent
        ledger = ClaimLedger()
        ledger.apply(bundle, root)
        dispositions = ledger.dispositions()
        existing_hashes = {str(r.get("claim_hash", "")) for r in self.records()}

        imported = {"verified_conclusion": 0, "failed_path": 0, "research_note": 0, "skipped_existing": 0}
        for cid, claim in ledger.claims.items():
            disp = dispositions.get(cid, "open")
            stmt = claim.statement.strip()
            body = f"{stmt}\n\nScope: {claim.scope}\nGap: {claim.gap}"
            c_hash = stable_claim_hash(f"{cid}\n{body}")
            if c_hash in existing_hashes:
                imported["skipped_existing"] += 1
                continue
            low = f"{cid} {stmt}".lower()
            is_obstruction = any(k in low for k in ("obstruct", "impossible", "unsat", "barrier", "refut", "rigid", "forbid", "exclud"))
            if disp in {"formally_verified", "machine_checked"}:
                rtype = "verified_conclusion"
                tier = disp
                self.append_verification_digest(
                    claim=stmt,
                    proof=f"Imported from ClaimLedger {cid} ({disp})",
                    tier=disp,
                    scope="intermediate",
                    passed=True,
                    summary=f"Imported verified claim {cid} ({disp})",
                )
            elif disp == "refuted" or (disp == "blocked" and is_obstruction):
                rtype = "failed_path"
                tier = disp
            else:
                rtype = "research_note"
                tier = disp

            self.append(
                record_type=rtype,
                title=cid,
                summary=stmt[:320],
                content=body,
                tags=["claim_ledger", disp, *(["obstruction"] if is_obstruction else [])],
                source_refs=[str(bundle_path.name)],
                verification_tier=tier,
                metadata={"claim_id": cid, "disposition": disp, "dependencies": list(claim.dependencies)},
                rebuild_views=False,
            )
            existing_hashes.add(c_hash)
            imported[rtype] += 1

        self.rebuild_markdown_views()
        return imported


class GlobalKnowledgeStore:
    """Cross-project verified conclusion store with strict anti-draft promotion gating."""

    def __init__(self, knowledge_dir: str | Path) -> None:
        self.knowledge_dir = Path(knowledge_dir).resolve()
        self.knowledge_dir.mkdir(parents=True, exist_ok=True)
        self.db_path = self.knowledge_dir / "conclusions.sqlite3"
        self.markdown_path = self.knowledge_dir / "KNOWLEDGE.md"
        self._ensure_schema()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.db_path))
        conn.row_factory = sqlite3.Row
        return conn

    def _ensure_schema(self) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS conclusions (
                    claim_hash TEXT PRIMARY KEY,
                    title TEXT NOT NULL,
                    statement TEXT NOT NULL,
                    scope TEXT NOT NULL,
                    verification_tier TEXT NOT NULL,
                    project_slug TEXT NOT NULL,
                    source_refs_json TEXT NOT NULL,
                    tags_json TEXT NOT NULL,
                    created_at TEXT NOT NULL
                )
                """
            )
            conn.commit()

    def check_conclusion_gate(
        self,
        *,
        log_store: ResearchLogStore,
        title: str,
        statement: str,
        verification_tier: str,
    ) -> tuple[bool, str]:
        tier = str(verification_tier or "").strip()
        if tier not in VERIFIED_KNOWLEDGE_TIERS:
            return (
                False,
                f"Rejected promotion: verification_tier={tier!r} is not in {sorted(VERIFIED_KNOWLEDGE_TIERS)}. "
                "Keep unverified claims in project research_log only.",
            )
        verified_hashes = log_store.verified_claim_hashes()
        h_stmt = stable_claim_hash(statement)
        h_both = stable_claim_hash(f"{title}\n{statement}")
        if h_stmt in verified_hashes or h_both in verified_hashes:
            return True, "Matched passed verification digest claim_hash."
        # Secondary overlap check against passed verification records in the project log.
        for item in reversed(log_store.verification_digests()[-50:]):
            if not item.get("passed"):
                continue
            if _overlap_score(statement, str(item.get("summary", ""))) >= 0.45:
                return True, "Matched recent passed verification digest."
        return (
            False,
            "Rejected promotion: no passed verification digest matches this conclusion in memory/verification.jsonl.",
        )

    def promote(
        self,
        *,
        log_store: ResearchLogStore,
        project_slug: str,
        title: str,
        statement: str,
        scope: str = "",
        verification_tier: str = "l2_pessimistic",
        source_refs: Sequence[str] = (),
        tags: Sequence[str] = (),
    ) -> dict[str, Any]:
        allowed, reason = self.check_conclusion_gate(
            log_store=log_store,
            title=title,
            statement=statement,
            verification_tier=verification_tier,
        )
        if not allowed:
            return {"promoted": False, "reason": reason}
        c_hash = stable_claim_hash(statement)
        now = utc_now()
        with self._connect() as conn:
            conn.execute(
                """
                INSERT OR REPLACE INTO conclusions (
                    claim_hash, title, statement, scope, verification_tier,
                    project_slug, source_refs_json, tags_json, created_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    c_hash,
                    str(title).strip(),
                    str(statement).strip(),
                    str(scope).strip(),
                    str(verification_tier).strip(),
                    str(project_slug).strip(),
                    json.dumps([str(r) for r in source_refs], ensure_ascii=False),
                    json.dumps([str(t) for t in tags], ensure_ascii=False),
                    now,
                ),
            )
            conn.commit()
        self._render_markdown()
        return {"promoted": True, "claim_hash": c_hash, "reason": reason}

    def search(self, query: str, *, limit: int = 5) -> list[dict[str, Any]]:
        with self._connect() as conn:
            rows = conn.execute("SELECT * FROM conclusions ORDER BY created_at DESC").fetchall()
        scored: list[tuple[float, sqlite3.Row]] = []
        for row in rows:
            blob = f"{row['title']}\n{row['statement']}\n{row['scope']}\n{row['tags_json']}"
            score = _overlap_score(query, blob) if query.strip() else 0.1
            if score > 0 or not query.strip():
                scored.append((score, row))
        scored.sort(key=lambda pair: (pair[0], str(pair[1]["created_at"])), reverse=True)
        return [
            {
                "claim_hash": row["claim_hash"],
                "title": row["title"],
                "statement": row["statement"],
                "scope": row["scope"],
                "verification_tier": row["verification_tier"],
                "project_slug": row["project_slug"],
                "source_refs": json.loads(row["source_refs_json"]),
                "tags": json.loads(row["tags_json"]),
                "created_at": row["created_at"],
                "score": round(float(score), 4),
            }
            for score, row in scored[: max(1, int(limit))]
        ]

    def _render_markdown(self) -> None:
        with self._connect() as conn:
            rows = conn.execute("SELECT * FROM conclusions ORDER BY created_at DESC").fetchall()
        lines = ["# PathWeaver Global Verified Knowledge", "", f"Verified conclusions: {len(rows)}", ""]
        for row in rows:
            lines.extend([
                f"## {row['title']}",
                f"_project=`{row['project_slug']}` · tier=`{row['verification_tier']}` · hash=`{row['claim_hash']}` · {row['created_at']}_",
                "",
                str(row["statement"]),
                "",
            ])
            if row["scope"]:
                lines.extend([f"Scope: {row['scope']}", ""])
        self.markdown_path.write_text("\n".join(lines).strip() + "\n", encoding="utf-8", newline="\n")


def save_project_state(project_dir: Path, payload: Mapping[str, Any]) -> None:
    atomic_json(project_dir / "project.json", dict(payload))


def load_project_state(project_dir: Path) -> dict[str, Any]:
    path = project_dir / "project.json"
    if not path.is_file():
        return {}
    data = read_json(path)
    return dict(data) if isinstance(data, Mapping) else {}


def canonical_digest(payload: Any) -> str:
    return hashlib.sha256(canonical_json(payload).encode("utf-8")).hexdigest()[:24]
