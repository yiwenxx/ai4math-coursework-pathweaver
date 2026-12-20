"""Unified, exposure-controlled toolset for PathWeaver autonomous mathematical research.

Provides project-local Python execution, live arXiv/Tavily/local literature search, typed memory &
session recall, progressive skill loading, L0 probes, Stage-1 quality gate, L2 pessimistic
verification, L3 selective Lean 4 checking, and explicit state commit — all pure Python stdlib.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any
from urllib import parse as urllib_parse
from urllib import request as urllib_request
import xml.etree.ElementTree as ET

from pathweaver.research.autonomous.context_budget import SessionArchive
from pathweaver.research.autonomous.quality_and_funnel import (
    VerificationFunnel,
    assess_problem_quality,
    can_enter_problem_solving,
)
from pathweaver.research.autonomous.research_log import (
    GlobalKnowledgeStore,
    ResearchLogStore,
    utc_now,
)
from pathweaver.research.autonomous.skills import SkillRegistry
from pathweaver.research.autonomous.stagnation import MathematicalStagnationMonitor, normalize_family


def _safe_project_path(project_dir: Path, relative_path: str) -> Path:
    rel = Path(str(relative_path or "").strip())
    if not str(rel) or rel.is_absolute():
        raise ValueError(f"Path must be project-relative: {relative_path!r}")
    resolved = (project_dir / rel).resolve()
    if not resolved.is_relative_to(project_dir):
        raise ValueError(f"Path escapes project directory: {relative_path!r}")
    return resolved


def _search_arxiv(query: str, *, max_results: int = 5, timeout: float = 12.0) -> list[dict[str, Any]]:
    encoded = urllib_parse.quote(str(query).strip())
    url = f"https://export.arxiv.org/api/query?search_query=all:{encoded}&start=0&max_results={max(1, min(10, int(max_results)))}"
    req = urllib_request.Request(url, headers={"User-Agent": "PathWeaver-AI4Math/0.3"})
    with urllib_request.urlopen(req, timeout=timeout) as resp:
        xml_text = resp.read().decode("utf-8", errors="replace")
    ns = {"a": "http://www.w3.org/2005/Atom"}
    root = ET.fromstring(xml_text)
    items: list[dict[str, Any]] = []
    for entry in root.findall("a:entry", ns):
        title = " ".join((entry.findtext("a:title", default="", namespaces=ns)).split())
        summary = " ".join((entry.findtext("a:summary", default="", namespaces=ns)).split())
        link = entry.findtext("a:id", default="", namespaces=ns).strip()
        published = entry.findtext("a:published", default="", namespaces=ns)[:10]
        authors = [a.findtext("a:name", default="", namespaces=ns) for a in entry.findall("a:author", ns)][:5]
        items.append({
            "source": "arxiv",
            "title": title,
            "published": published,
            "authors": authors,
            "url": link,
            "summary": summary[:600],
        })
    return items


def _search_tavily(query: str, *, max_results: int = 5, timeout: float = 12.0) -> list[dict[str, Any]]:
    api_key = os.environ.get("TAVILY_API_KEY", "").strip()
    if not api_key:
        return []
    payload = json.dumps({
        "api_key": api_key,
        "query": str(query).strip(),
        "search_depth": "advanced",
        "max_results": max(1, min(10, int(max_results))),
    }).encode("utf-8")
    req = urllib_request.Request(
        "https://api.tavily.com/search",
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with urllib_request.urlopen(req, timeout=timeout) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="replace"))
    out: list[dict[str, Any]] = []
    for item in data.get("results") or ():
        out.append({
            "source": "tavily",
            "title": str(item.get("title") or ""),
            "url": str(item.get("url") or ""),
            "summary": str(item.get("content") or "")[:600],
        })
    return out


def _search_local_references(project_dir: Path, query: str, *, max_results: int = 5) -> list[dict[str, Any]]:
    ref_dir = project_dir / "references"
    if not ref_dir.is_dir():
        return []
    tokens = [t.lower() for t in str(query or "").split() if len(t) >= 2]
    hits: list[tuple[int, dict[str, Any]]] = []
    for path in sorted(ref_dir.rglob("*")):
        if not path.is_file() or path.suffix.lower() not in {".md", ".txt", ".tex", ".json"}:
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        low = text.lower()
        score = sum(1 for tok in tokens if tok in low) if tokens else 1
        if score > 0:
            hits.append((
                score,
                {
                    "source": "local_reference",
                    "path": path.relative_to(project_dir).as_posix(),
                    "score": score,
                    "snippet": text[:600],
                },
            ))
    hits.sort(key=lambda pair: pair[0], reverse=True)
    return [item for _, item in hits[:max_results]]


class ResearchToolSuite:
    """Exposure-filtered tool registry backed by PathWeaver's real verifiers and research stores."""

    def __init__(
        self,
        *,
        project_dir: str | Path,
        project_state: dict[str, Any],
        log_store: ResearchLogStore,
        knowledge_store: GlobalKnowledgeStore,
        skill_registry: SkillRegistry,
        stagnation: MathematicalStagnationMonitor,
        funnel: VerificationFunnel,
        archive: SessionArchive,
        router: Any = None,
        tools_include: Sequence[str] = (),
        tools_exclude: Sequence[str] = (),
        allow_network_literature: bool = True,
    ) -> None:
        self.project_dir = Path(project_dir).resolve()
        self.project_state = project_state
        self.log_store = log_store
        self.knowledge_store = knowledge_store
        self.skill_registry = skill_registry
        self.stagnation = stagnation
        self.funnel = funnel
        self.archive = archive
        self.router = router
        self.tools_include = frozenset(str(t).strip() for t in tools_include if str(t).strip())
        self.tools_exclude = frozenset(str(t).strip() for t in tools_exclude if str(t).strip())
        self.allow_network_literature = bool(allow_network_literature)
        self._specs = self._build_specs()

    def _is_exposed(self, name: str) -> bool:
        if self.tools_include and name not in self.tools_include:
            return False
        if name in self.tools_exclude:
            return False
        return True

    def tool_schemas(self) -> list[dict[str, Any]]:
        schemas: list[dict[str, Any]] = []
        for name, spec in self._specs.items():
            if not self._is_exposed(name):
                continue
            schemas.append({
                "type": "function",
                "function": {
                    "name": name,
                    "description": spec["description"],
                    "parameters": spec["parameters"],
                },
            })
        return schemas

    def dispatch(self, name: str, arguments: Mapping[str, Any] | str) -> dict[str, Any]:
        if isinstance(arguments, str):
            try:
                args = json.loads(arguments) if arguments.strip() else {}
            except json.JSONDecodeError as exc:
                return {"error": f"Invalid JSON arguments for {name}: {exc}"}
        else:
            args = dict(arguments or {})
        if name not in self._specs or not self._is_exposed(name):
            return {"error": f"Tool `{name}` is not exposed in the active research configuration."}
        handler: Callable[..., Any] = self._specs[name]["handler"]
        try:
            result = handler(**args)
        except TypeError as exc:
            return {"error": f"Invalid arguments for `{name}`: {exc}"}
        except Exception as exc:
            return {"error": f"Tool `{name}` raised {type(exc).__name__}: {exc}"}
        return result if isinstance(result, dict) else {"result": result}

    # ---------------- Tool Implementations ----------------

    def _run_python_script(
        self,
        *,
        code: str = "",
        relative_path: str = "",
        args: Sequence[str] = (),
        timeout_seconds: int = 30,
    ) -> dict[str, Any]:
        timeout = max(2, min(120, int(timeout_seconds)))
        if relative_path:
            script_path = _safe_project_path(self.project_dir, relative_path)
            if code:
                script_path.parent.mkdir(parents=True, exist_ok=True)
                script_path.write_text(code, encoding="utf-8", newline="\n")
            if not script_path.is_file():
                return {"ok": False, "error": f"Script does not exist: {relative_path}"}
        elif code:
            script_path = self.project_dir / "workspace" / "scripts" / "scratch_probe.py"
            script_path.parent.mkdir(parents=True, exist_ok=True)
            script_path.write_text(code, encoding="utf-8", newline="\n")
        else:
            return {"ok": False, "error": "Provide either `code` or `relative_path`."}

        cmd = [sys.executable, str(script_path), *[str(a) for a in (args or ())]]
        try:
            proc = subprocess.run(
                cmd,
                cwd=str(self.project_dir),
                capture_output=True,
                text=True,
                timeout=timeout,
            )
            return {
                "ok": proc.returncode == 0,
                "returncode": proc.returncode,
                "script": script_path.relative_to(self.project_dir).as_posix(),
                "stdout": proc.stdout[:12000],
                "stderr": proc.stderr[:4000],
            }
        except subprocess.TimeoutExpired:
            return {
                "ok": False,
                "returncode": -1,
                "script": script_path.relative_to(self.project_dir).as_posix(),
                "error": f"Python script timed out after {timeout}s.",
            }

    def _literature_search(self, *, query: str, max_results: int = 5, include_web: bool = True) -> dict[str, Any]:
        results: list[dict[str, Any]] = []
        errors: list[str] = []
        results.extend(_search_local_references(self.project_dir, query, max_results=max_results))
        if self.allow_network_literature and include_web:
            try:
                results.extend(_search_arxiv(query, max_results=max_results))
            except Exception as exc:
                errors.append(f"arxiv: {type(exc).__name__}: {exc}")
            try:
                results.extend(_search_tavily(query, max_results=max_results))
            except Exception as exc:
                errors.append(f"tavily: {type(exc).__name__}: {exc}")
        return {
            "query": query,
            "count": len(results),
            "results": results[: max(1, int(max_results) * 2)],
            "errors": errors,
        }

    def _query_memory(self, *, query: str, types: Sequence[str] | None = None, limit: int = 5) -> dict[str, Any]:
        hits = self.log_store.search(query=query, types=types, limit=max(1, min(12, int(limit))))
        return {"query": query, "count": len(hits), "records": hits}

    def _search_knowledge(self, *, query: str, limit: int = 5) -> dict[str, Any]:
        hits = self.knowledge_store.search(query=query, limit=max(1, min(12, int(limit))))
        return {"query": query, "count": len(hits), "conclusions": hits}

    def _query_session_records(self, *, query: str = "", event_id: str = "", limit: int = 5) -> dict[str, Any]:
        hits = self.archive.query_records(query=query, event_id=event_id, limit=max(1, min(10, int(limit))))
        return {"count": len(hits), "records": hits}

    def _read_workspace_file(self, *, relative_path: str, max_chars: int = 8000) -> dict[str, Any]:
        path = _safe_project_path(self.project_dir, relative_path)
        if not path.is_file():
            return {"exists": False, "path": relative_path}
        text = path.read_text(encoding="utf-8", errors="replace")
        cap = max(500, min(24000, int(max_chars)))
        return {
            "exists": True,
            "path": relative_path,
            "total_chars": len(text),
            "truncated": len(text) > cap,
            "content": text[:cap],
        }

    def _write_workspace_file(self, *, relative_path: str, content: str, append: bool = False) -> dict[str, Any]:
        path = _safe_project_path(self.project_dir, relative_path)
        path.parent.mkdir(parents=True, exist_ok=True)
        if append and path.is_file():
            with path.open("a", encoding="utf-8", newline="\n") as handle:
                handle.write(str(content))
        else:
            path.write_text(str(content), encoding="utf-8", newline="\n")
        return {"written": True, "path": relative_path, "bytes": path.stat().st_size}

    def _load_skill_definition(self, *, slug: str) -> dict[str, Any]:
        skill = self.skill_registry.get(slug)
        if skill is None:
            return {"found": False, "slug": slug, "available": [s.slug for s in self.skill_registry.list_skills()]}
        return {
            "found": True,
            "slug": skill.slug,
            "title": skill.title,
            "stage": skill.stage,
            "allowed_tools": list(skill.allowed_tools),
            "body": skill.body,
        }

    def _create_skill(
        self,
        *,
        slug: str,
        title: str,
        usage_hint: str,
        body: str,
        stage: str = "both",
        allowed_tools: Sequence[str] = (),
        overwrite: bool = False,
    ) -> dict[str, Any]:
        return self.skill_registry.create_skill(
            slug=slug,
            title=title,
            usage_hint=usage_hint,
            body=body,
            stage=stage,
            allowed_tools=allowed_tools,
            overwrite=overwrite,
        )

    def _run_l0_probe(
        self,
        *,
        claim: str = "",
        colors: Sequence[int] | None = None,
        cyclic: bool = False,
        prime_field_p: int | None = None,
        poly_coeffs: Sequence[int] | None = None,
        expected_upper_exponent: float | None = None,
        expected_lower_exponent: float | None = None,
        ansatz_family: str = "",
        track: str = "main_breakthrough",
    ) -> dict[str, Any]:
        return self.funnel.run_l0_probe(
            claim=claim,
            colors=colors,
            cyclic=cyclic,
            prime_field_p=prime_field_p,
            poly_coeffs=poly_coeffs,
            expected_upper_exponent=expected_upper_exponent,
            expected_lower_exponent=expected_lower_exponent,
            ansatz_family=ansatz_family,
            track=track,
        )

    def _assess_problem_quality(
        self,
        *,
        problem: str,
        context: str = "",
        ansatz_family: str = "",
        expected_upper_exponent: float | None = None,
        expected_lower_exponent: float | None = None,
        track: str = "main_breakthrough",
        escape_justification: str = "",
        set_as_active: bool = True,
    ) -> dict[str, Any]:
        full_context = (self.stagnation.format_prompt_block() + "\n\n" + str(context or "")).strip()
        review = assess_problem_quality(
            problem=problem,
            context=full_context,
            stagnation=self.stagnation,
            router=self.router,
            ansatz_family=ansatz_family,
            expected_upper_exponent=expected_upper_exponent,
            expected_lower_exponent=expected_lower_exponent,
            track=track,
            escape_justification=escape_justification,
        )
        if set_as_active:
            self.project_state["active_problem"] = str(problem).strip()
            self.project_state["problem_review"] = review
            if review.get("passed"):
                self.project_state["stage"] = "problem_solving"
            (self.project_dir / "workspace" / "problem.md").write_text(
                f"# Active Research Problem\n\n_Track: `{track}` · Family: `{ansatz_family or 'unspecified'}` · Updated: {utc_now()}_\n\n{problem.strip()}\n",
                encoding="utf-8",
                newline="\n",
            )
            self.log_store.append(
                record_type="problem",
                title=f"Problem Quality Gate ({'PASSED' if review['passed'] else 'REJECTED'})",
                summary=review.get("rationale", "")[:320],
                content=f"{problem}\n\nQuality review: {json.dumps(review.get('quality_scores'), ensure_ascii=False)}\nVetoes: {review.get('preflight_vetoes')}",
                ansatz_family=ansatz_family,
                verification_tier="quality_passed" if review["passed"] else "quality_rejected",
                tags=["problem_design", track, "passed" if review["passed"] else "rejected"],
            )
        return review

    def _verify_dimension(
        self,
        *,
        dimension: str,
        claim: str,
        proof: str,
        context: str = "",
        scope: str = "intermediate",
    ) -> dict[str, Any]:
        return self.funnel.verify_dimension(dimension=dimension, claim=claim, proof=proof, context=context, scope=scope)

    def _verify_overall(
        self,
        *,
        claim: str,
        proof: str,
        context: str = "",
        scope: str = "intermediate",
        review_count: int | None = None,
    ) -> dict[str, Any]:
        res = self.funnel.verify_overall(claim=claim, proof=proof, context=context, scope=scope, review_count=review_count)
        if scope == "final" and res.get("passed"):
            self.project_state["final_verified"] = True
            self.project_state["final_claim"] = claim[:2000]
            self.log_store.append(
                record_type="project_result",
                title="Final Verified Project Result",
                summary=res["summary"],
                content=f"Claim:\n{claim}\n\nProof:\n{proof[:8000]}",
                verification_tier="l2_pessimistic",
                tags=["project_result", "final", "verified"],
            )
        return res

    def _lean_check_claim(
        self,
        *,
        theorem_name: str,
        statement: str,
        proof_source: str,
        imports: Sequence[str] = (),
        preamble: str = "",
        priority: str = "core_breakthrough",
        require_l2_gate: bool = True,
        claim_text: str = "",
    ) -> dict[str, Any]:
        return self.funnel.check_l3_lean_claim(
            theorem_name=theorem_name,
            statement=statement,
            proof_source=proof_source,
            imports=imports,
            preamble=preamble,
            priority=priority,
            require_l2_gate=require_l2_gate,
            claim_text=claim_text,
        )

    def _record_research_artifact(
        self,
        *,
        record_type: str,
        title: str,
        summary: str,
        content: str = "",
        ansatz_family: str = "",
        tags: Sequence[str] = (),
        source_refs: Sequence[str] = (),
    ) -> dict[str, Any]:
        return self.log_store.append(
            record_type=record_type,
            title=title,
            summary=summary,
            content=content,
            ansatz_family=ansatz_family,
            tags=tags,
            source_refs=source_refs,
        )

    def _record_failed_path(
        self,
        *,
        title: str,
        summary: str,
        ansatz_family: str = "",
        failure_kind: str = "technical",
        blacklist_family: bool = False,
        content: str = "",
    ) -> dict[str, Any]:
        kind = str(failure_kind or "technical").strip().lower()
        if (kind == "structural" or blacklist_family) and ansatz_family:
            self.stagnation.blacklist_family(ansatz_family, summary)
        rec = self.log_store.append(
            record_type="failed_path",
            title=title,
            summary=summary,
            content=content or summary,
            ansatz_family=ansatz_family,
            tags=["failed_path", kind, *([f"family:{normalize_family(ansatz_family)}"] if ansatz_family else [])],
        )
        return {"recorded": True, "record_id": rec["id"], "blacklisted": bool(kind == "structural" or blacklist_family)}

    def _record_counterexample(
        self,
        *,
        title: str,
        summary: str,
        witness: str,
        ansatz_family: str = "",
        source_refs: Sequence[str] = (),
    ) -> dict[str, Any]:
        rec = self.log_store.append(
            record_type="counterexample",
            title=title,
            summary=summary,
            content=f"{summary}\n\nWitness:\n{witness}",
            ansatz_family=ansatz_family,
            verification_tier="l0_probe",
            tags=["counterexample"],
            source_refs=source_refs,
        )
        return {"recorded": True, "record_id": rec["id"]}

    def _store_verified_conclusion(
        self,
        *,
        title: str,
        statement: str,
        scope: str = "",
        verification_tier: str = "l2_pessimistic",
        tags: Sequence[str] = (),
        source_refs: Sequence[str] = (),
    ) -> dict[str, Any]:
        slug = str(self.project_state.get("project_slug") or self.project_dir.name)
        res = self.knowledge_store.promote(
            log_store=self.log_store,
            project_slug=slug,
            title=title,
            statement=statement,
            scope=scope,
            verification_tier=verification_tier,
            source_refs=source_refs,
            tags=tags,
        )
        if res.get("promoted"):
            self.log_store.append(
                record_type="verified_conclusion",
                title=title,
                summary=statement[:320],
                content=f"{statement}\n\nScope: {scope}",
                verification_tier=verification_tier,
                tags=["verified_conclusion", *tags],
                source_refs=source_refs,
            )
        return res

    def _commit_turn(
        self,
        *,
        summary: str,
        next_action: str = "",
        current_focus: str = "",
        current_claim: str = "",
        ansatz_family: str = "",
        upper_exponent: float | None = None,
        lower_exponent: float | None = None,
        outcome_kind: str = "progress",
        verification_verdict: str = "",
        blocker: str = "",
        stage_request: str = "",
        is_derived_conjecture: bool = False,
    ) -> dict[str, Any]:
        if stage_request == "problem_solving":
            ok, reason = can_enter_problem_solving(self.project_state)
            if ok:
                self.project_state["stage"] = "problem_solving"
            else:
                self.project_state["stage"] = "problem_design"
                blocker = blocker or reason
        elif stage_request == "problem_design":
            self.project_state["stage"] = "problem_design"

        self.project_state["last_summary"] = str(summary).strip()[:1000]
        if next_action:
            self.project_state["next_action"] = str(next_action).strip()[:600]
        if current_focus:
            self.project_state["current_focus"] = str(current_focus).strip()[:400]
        if current_claim:
            self.project_state["current_claim"] = str(current_claim).strip()[:600]
        self.project_state["blocker"] = str(blocker or "").strip()[:400]

        sig = f"{self.project_state.get('stage')}|{ansatz_family}|{current_claim[:120]}|{blocker[:120]}"
        stag_event = self.stagnation.record_turn(
            ansatz_family=ansatz_family,
            upper_exponent=upper_exponent,
            lower_exponent=lower_exponent,
            outcome_kind=outcome_kind,
            verification_verdict=verification_verdict,
            workflow_signature=sig,
            is_derived_conjecture=is_derived_conjecture,
            note=summary,
        )
        self.project_state["stagnation"] = self.stagnation.to_dict()
        return {"committed": True, "stage": self.project_state.get("stage"), "stagnation_event": stag_event}

    # ---------------- Schema Registry ----------------

    def _build_specs(self) -> dict[str, dict[str, Any]]:
        return {
            "run_python_script": {
                "description": "Execute a bounded project-local Python script for toy examples, numerical scaling checks, or counterexample search.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "code": {"type": "string", "description": "Python source code to write and execute."},
                        "relative_path": {"type": "string", "description": "Optional project-relative script path (e.g. workspace/scripts/probe.py)."},
                        "args": {"type": "array", "items": {"type": "string"}},
                        "timeout_seconds": {"type": "integer"},
                    },
                },
                "handler": self._run_python_script,
            },
            "literature_search": {
                "description": "Search arXiv, Tavily web search (if TAVILY_API_KEY set), and local project references for known bounds, methods, and cross-domain analogies.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "query": {"type": "string"},
                        "max_results": {"type": "integer"},
                        "include_web": {"type": "boolean"},
                    },
                    "required": ["query"],
                },
                "handler": self._literature_search,
            },
            "query_memory": {
                "description": "Search typed project research_log records (problem, verified_conclusion, verification, project_result, counterexample, failed_path, research_note).",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "query": {"type": "string"},
                        "types": {"type": "array", "items": {"type": "string"}},
                        "limit": {"type": "integer"},
                    },
                    "required": ["query"],
                },
                "handler": self._query_memory,
            },
            "search_knowledge": {
                "description": "Search the global cross-project store of strictly verified mathematical conclusions.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "query": {"type": "string"},
                        "limit": {"type": "integer"},
                    },
                    "required": ["query"],
                },
                "handler": self._search_knowledge,
            },
            "query_session_records": {
                "description": "Recover exact archived tool outputs (by event_id) or search raw session logs.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "query": {"type": "string"},
                        "event_id": {"type": "string"},
                        "limit": {"type": "integer"},
                    },
                },
                "handler": self._query_session_records,
            },
            "read_workspace_file": {
                "description": "Read a project-relative file (e.g. workspace/problem.md, workspace/blueprint.md, memory/by_type/failed_path.md).",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "relative_path": {"type": "string"},
                        "max_chars": {"type": "integer"},
                    },
                    "required": ["relative_path"],
                },
                "handler": self._read_workspace_file,
            },
            "write_workspace_file": {
                "description": "Write or append to a project-relative workspace file (e.g. workspace/blueprint.md or scripts).",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "relative_path": {"type": "string"},
                        "content": {"type": "string"},
                        "append": {"type": "boolean"},
                    },
                    "required": ["relative_path", "content"],
                },
                "handler": self._write_workspace_file,
            },
            "load_skill_definition": {
                "description": "Load the full methodological instructions for a skill slug before performing a nontrivial research step.",
                "parameters": {
                    "type": "object",
                    "properties": {"slug": {"type": "string"}},
                    "required": ["slug"],
                },
                "handler": self._load_skill_definition,
            },
            "create_skill": {
                "description": "Persist a reusable project-local mathematical method or verification workflow as a Markdown skill.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "slug": {"type": "string"},
                        "title": {"type": "string"},
                        "usage_hint": {"type": "string"},
                        "body": {"type": "string"},
                        "stage": {"type": "string"},
                        "allowed_tools": {"type": "array", "items": {"type": "string"}},
                        "overwrite": {"type": "boolean"},
                    },
                    "required": ["slug", "title", "usage_hint", "body"],
                },
                "handler": self._create_skill,
            },
            "run_l0_probe": {
                "description": "Run zero-LLM-token L0 fast falsifiers (4-AP/cyclic verifier, finite-field shear probe, and anti-spin/exponent veto).",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "claim": {"type": "string"},
                        "colors": {"type": "array", "items": {"type": "integer"}},
                        "cyclic": {"type": "boolean"},
                        "prime_field_p": {"type": "integer"},
                        "poly_coeffs": {"type": "array", "items": {"type": "integer"}},
                        "expected_upper_exponent": {"type": "number"},
                        "expected_lower_exponent": {"type": "number"},
                        "ansatz_family": {"type": "string"},
                        "track": {"type": "string"},
                    },
                },
                "handler": self._run_l0_probe,
            },
            "assess_problem_quality": {
                "description": "Mandatory Stage-1 quality-assessor gate (preflight anti-spin veto + weighted Impact/Feasibility/Novelty/Richness review).",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "problem": {"type": "string"},
                        "context": {"type": "string"},
                        "ansatz_family": {"type": "string"},
                        "expected_upper_exponent": {"type": "number"},
                        "expected_lower_exponent": {"type": "number"},
                        "track": {"type": "string", "enum": ["main_breakthrough", "derived_conjecture"]},
                        "escape_justification": {"type": "string"},
                        "set_as_active": {"type": "boolean"},
                    },
                    "required": ["problem"],
                },
                "handler": self._assess_problem_quality,
            },
            "verify_correctness_assumption": {
                "description": "Run L2 pessimistic verification focusing specifically on hypotheses, quantifiers, and hidden assumptions.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "claim": {"type": "string"},
                        "proof": {"type": "string"},
                        "context": {"type": "string"},
                        "scope": {"type": "string", "enum": ["intermediate", "final"]},
                    },
                    "required": ["claim", "proof"],
                },
                "handler": lambda **kw: self._verify_dimension(dimension="assumption", **kw),
            },
            "verify_correctness_computation": {
                "description": "Run L2 pessimistic verification focusing specifically on algebra, inequalities, and asymptotic exponents.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "claim": {"type": "string"},
                        "proof": {"type": "string"},
                        "context": {"type": "string"},
                        "scope": {"type": "string", "enum": ["intermediate", "final"]},
                    },
                    "required": ["claim", "proof"],
                },
                "handler": lambda **kw: self._verify_dimension(dimension="computation", **kw),
            },
            "verify_correctness_logic": {
                "description": "Run L2 pessimistic verification focusing specifically on proof flow, gaps, and reduction completeness.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "claim": {"type": "string"},
                        "proof": {"type": "string"},
                        "context": {"type": "string"},
                        "scope": {"type": "string", "enum": ["intermediate", "final"]},
                    },
                    "required": ["claim", "proof"],
                },
                "handler": lambda **kw: self._verify_dimension(dimension="logic", **kw),
            },
            "verify_overall": {
                "description": "Run full 3-dimension L2 pessimistic verification (Assumption + Computation + Logic) with claim-hash caching.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "claim": {"type": "string"},
                        "proof": {"type": "string"},
                        "context": {"type": "string"},
                        "scope": {"type": "string", "enum": ["intermediate", "final"]},
                        "review_count": {"type": "integer"},
                    },
                    "required": ["claim", "proof"],
                },
                "handler": self._verify_overall,
            },
            "lean_check_claim": {
                "description": "L3 selective Lean 4 kernel verification (statement-locked, #print axioms audited). Reserve for L0-L2 verified breakthroughs or reusable infrastructure.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "theorem_name": {"type": "string"},
                        "statement": {"type": "string"},
                        "proof_source": {"type": "string"},
                        "imports": {"type": "array", "items": {"type": "string"}},
                        "preamble": {"type": "string"},
                        "priority": {"type": "string", "enum": ["core_breakthrough", "reusable_infrastructure", "derived_conjecture", "transitional"]},
                        "require_l2_gate": {"type": "boolean"},
                        "claim_text": {"type": "string"},
                    },
                    "required": ["theorem_name", "statement", "proof_source"],
                },
                "handler": self._lean_check_claim,
            },
            "record_research_artifact": {
                "description": "Append a typed entry to the project research log.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "record_type": {"type": "string"},
                        "title": {"type": "string"},
                        "summary": {"type": "string"},
                        "content": {"type": "string"},
                        "ansatz_family": {"type": "string"},
                        "tags": {"type": "array", "items": {"type": "string"}},
                        "source_refs": {"type": "array", "items": {"type": "string"}},
                    },
                    "required": ["record_type", "title", "summary"],
                },
                "handler": self._record_research_artifact,
            },
            "record_failed_path": {
                "description": "Record a failed strategy and classify as `technical` vs `structural` (blacklisting structurally dead ansatz families).",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "title": {"type": "string"},
                        "summary": {"type": "string"},
                        "ansatz_family": {"type": "string"},
                        "failure_kind": {"type": "string", "enum": ["technical", "structural"]},
                        "blacklist_family": {"type": "boolean"},
                        "content": {"type": "string"},
                    },
                    "required": ["title", "summary"],
                },
                "handler": self._record_failed_path,
            },
            "record_counterexample": {
                "description": "Record a concrete counterexample refuting a conjecture or intermediate lemma.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "title": {"type": "string"},
                        "summary": {"type": "string"},
                        "witness": {"type": "string"},
                        "ansatz_family": {"type": "string"},
                        "source_refs": {"type": "array", "items": {"type": "string"}},
                    },
                    "required": ["title", "summary", "witness"],
                },
                "handler": self._record_counterexample,
            },
            "store_verified_conclusion": {
                "description": "Promote a strictly verified conclusion (matching memory/verification.jsonl) into the cross-project global knowledge store.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "title": {"type": "string"},
                        "statement": {"type": "string"},
                        "scope": {"type": "string"},
                        "verification_tier": {"type": "string"},
                        "tags": {"type": "array", "items": {"type": "string"}},
                        "source_refs": {"type": "array", "items": {"type": "string"}},
                    },
                    "required": ["title", "statement"],
                },
                "handler": self._store_verified_conclusion,
            },
            "commit_turn": {
                "description": "Commit structured turn state (active focus, claim, ansatz family, exponents, blocker, next action) and update mathematical stagnation monitor.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "summary": {"type": "string"},
                        "next_action": {"type": "string"},
                        "current_focus": {"type": "string"},
                        "current_claim": {"type": "string"},
                        "ansatz_family": {"type": "string"},
                        "upper_exponent": {"type": "number"},
                        "lower_exponent": {"type": "number"},
                        "outcome_kind": {"type": "string", "enum": ["progress", "obstruction", "failed_path", "verification", "consolidation"]},
                        "verification_verdict": {"type": "string"},
                        "blocker": {"type": "string"},
                        "stage_request": {"type": "string", "enum": ["", "problem_design", "problem_solving"]},
                        "is_derived_conjecture": {"type": "boolean"},
                    },
                    "required": ["summary"],
                },
                "handler": self._commit_turn,
            },
        }
