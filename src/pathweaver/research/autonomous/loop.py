"""Moonshine-inspired autonomous mathematical research loop powered by PathWeaver's verification stack.

Orchestrates:
- Frozen Prefix-Cache-safe system instructions + progressive-disclosure skill index.
- Dual-stage adaptive loop (Stage 1: Problem Design + mandatory `assess_problem_quality` gate <->
  Stage 2: Problem Solving with L0 Python/domain probes, L2 3-dimension pessimistic verification,
  and L3 selective Lean 4 kernel formalization).
- 3-slot model router (`main` / `verification` / `archival` with archival->main fallback).
- Mathematical theory-level stagnation monitoring & structural-failure family blacklisting.
- Durable turn checkpoints, gzip tool payload archival, and non-overwriting incremental reports.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Any

from pathweaver.research.autonomous.context_budget import ContextBudgetManager, SessionArchive
from pathweaver.research.autonomous.presets import get_preset
from pathweaver.research.autonomous.providers import ProviderSlotConfig, ThreeSlotProviderRouter
from pathweaver.research.autonomous.quality_and_funnel import VerificationFunnel, can_enter_problem_solving
from pathweaver.research.autonomous.research_log import (
    GlobalKnowledgeStore,
    ResearchLogStore,
    load_project_state,
    save_project_state,
    utc_now,
)
from pathweaver.research.autonomous.skills import SkillRegistry
from pathweaver.research.autonomous.stagnation import MathematicalStagnationMonitor


FROZEN_RESEARCH_SYSTEM_PROMPT = """You are PathWeaver Autonomous Mathematical Researcher — uniting Moonshine's exploratory research discipline with PathWeaver's hard verification kernel.

Core Working Contract (frozen prefix):
1. Dual-Stage Discipline:
   - Stage 1 (`problem_design`): Literature scan (`literature_search`), toy probing (`run_python_script`, `run_l0_probe`), cross-domain ideation, and formulating a concrete, non-trivial target. You MUST pass `assess_problem_quality` before entering Stage 2.
   - Stage 2 (`problem_solving`): Decompose into subgoals (attack the single riskiest bottleneck FIRST), run L0 Python/domain probes before long derivations, run L2 `verify_overall` before trusting claims, and reserve L3 `lean_check_claim` ONLY for L0-L2 verified breakthroughs or high-reuse infrastructure.
2. Anti-Spin & Anti-Spec-Hacking Rules:
   - NEVER revisit structurally blocked ansatz families or farm micro-variants of restricted-family obstructions.
   - NEVER polish iterated-log factors inside a locked leading exponent on the main breakthrough track.
   - NEVER pass exponential-sum re-encodings of the original extremal problem as an explicit asymptotic formula.
   - Classify repeated failures honestly via `record_failed_path(failure_kind="structural", blacklist_family=True)` and pivot via `strengthening-agent` or `cross-domain-explore`.
3. Cost-Ordered Verification Funnel:
   - L0 (`run_python_script` / `run_l0_probe`, 0 LLM tokens) -> L1 (`assess_problem_quality` + `literature_search`) -> L2 (`verify_overall`, claim-hash cached) -> L3 (`lean_check_claim`, strictly gated).
4. Progressive Skill Disclosure & State Hygiene:
   - Call `load_skill_definition(slug)` before substantial skill-guided work.
   - End every substantive turn by calling `commit_turn` with exact stage, ansatz family, exponents, blocker, and next concrete action.
"""


def _new_session_id() -> str:
    stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S")
    suffix = hashlib.sha256(f"{stamp}:{utc_now()}".encode("utf-8")).hexdigest()[:6]
    return f"session-{stamp}-{suffix}"


def _default_project_state(project_slug: str) -> dict[str, Any]:
    now = utc_now()
    return {
        "schema_version": 1,
        "project_slug": project_slug,
        "stage": "problem_design",
        "active_problem": "",
        "problem_review": {},
        "current_focus": "Orient from project state, run literature/toy checks, and pass Stage-1 quality gate.",
        "current_claim": "",
        "blocker": "",
        "next_action": "",
        "last_summary": "",
        "final_verified": False,
        "final_claim": "",
        "stagnation": MathematicalStagnationMonitor().to_dict(),
        "providers": ThreeSlotProviderRouter().to_dict(),
        "exposure": {
            "tools_include": [],
            "tools_exclude": [],
            "skills_include": [],
            "skills_exclude": [],
        },
        "context": {
            "max_context_tokens": 48000,
            "protected_tail_messages": 10,
            "max_inline_tool_chars": 2400,
        },
        "verification": {
            "dimension_review_count": 1,
        },
        "pending_report_log_offset": 0,
        "latest_report_path": "",
        "usage_totals": {
            name: {"calls": 0, "input_tokens": 0, "cached_input_tokens": 0, "output_tokens": 0, "reasoning_tokens": 0}
            for name in ("main", "verification", "archival")
        },
        "created_at": now,
        "updated_at": now,
    }


def init_research_project(
    project_dir: str | Path,
    *,
    project_slug: str | None = None,
    problem_text: str = "",
    problem_file: str | Path | None = None,
    preset: str = "",
    claims_json: str | Path | None = None,
    formal_dir: str | Path | None = None,
) -> dict[str, Any]:
    """Initialize or refresh a persistent autonomous mathematical research project workspace."""
    root = Path(project_dir).resolve()
    root.mkdir(parents=True, exist_ok=True)
    log_store = ResearchLogStore(root)
    state = load_project_state(root)
    slug = str(project_slug or state.get("project_slug") or root.name)
    if not state:
        state = _default_project_state(slug)
    if formal_dir:
        state["formal_dir"] = str(Path(formal_dir).resolve())

    stagnation = MathematicalStagnationMonitor.from_dict(state.get("stagnation"))

    preset_data = get_preset(preset) if preset else {}
    if preset_data:
        if preset_data.get("best_upper_exponent") is not None:
            stagnation.best_upper_exponent = float(preset_data["best_upper_exponent"])
        if preset_data.get("best_lower_exponent") is not None:
            stagnation.best_lower_exponent = float(preset_data["best_lower_exponent"])
        for fam, reason in (preset_data.get("blocked_families") or {}).items():
            stagnation.blacklist_family(fam, reason)
        if not problem_text and not problem_file:
            problem_text = str(preset_data.get("problem_markdown") or "")
        if preset_data.get("initial_focus"):
            state["current_focus"] = str(preset_data["initial_focus"])
        existing_titles = {r.get("title") for r in log_store.records(types=("failed_path",))}
        for fp in preset_data.get("initial_failed_paths") or ():
            if fp["title"] not in existing_titles:
                log_store.append(
                    record_type="failed_path",
                    title=fp["title"],
                    summary=fp["summary"],
                    ansatz_family=fp.get("ansatz_family", ""),
                    tags=["preset", preset, "structural"],
                )

    if problem_file:
        problem_text = Path(problem_file).read_text(encoding="utf-8", errors="replace").strip()

    if problem_text.strip():
        state["active_problem"] = problem_text.strip()
        (root / "workspace" / "problem.md").write_text(problem_text.strip() + "\n", encoding="utf-8", newline="\n")
        if not log_store.records(types=("problem",)):
            log_store.append(
                record_type="problem",
                title=f"Initial Problem ({slug})",
                summary=problem_text.strip().splitlines()[0][:240],
                content=problem_text.strip(),
                tags=["initial_problem", *([preset] if preset else [])],
            )

    imported_claims: dict[str, int] | None = None
    if claims_json:
        imported_claims = log_store.import_claim_ledger(claims_json)

    state["stagnation"] = stagnation.to_dict()
    state["updated_at"] = utc_now()
    save_project_state(root, state)
    return {
        "project_dir": str(root),
        "project_slug": slug,
        "stage": state["stage"],
        "preset": preset or None,
        "blocked_families": sorted(stagnation.blocked_families.keys()),
        "imported_claims": imported_claims,
        "record_counts": log_store.counts_by_type(),
    }


def configure_project_provider(
    project_dir: str | Path,
    *,
    target: str,
    api_style: str | None = None,
    endpoint: str | None = None,
    model: str | None = None,
    api_key_env: str | None = None,
    reasoning_effort: str | None = None,
    reasoning_summary: str | None = None,
    inherit_main: bool | None = None,
) -> dict[str, Any]:
    root = Path(project_dir).resolve()
    state = load_project_state(root)
    if not state:
        state = _default_project_state(root.name)
    slot = target if target in {"main", "verification", "archival"} else "main"
    providers = dict(state.get("providers") or ThreeSlotProviderRouter().to_dict())
    cur = dict(providers.get(slot) or ProviderSlotConfig().to_dict())
    if api_style is not None:
        cur["api_style"] = api_style
    if endpoint is not None:
        cur["endpoint"] = endpoint
    if model is not None:
        cur["model"] = model
    if api_key_env is not None:
        cur["api_key_env"] = api_key_env
    if reasoning_effort is not None:
        cur["reasoning_effort"] = reasoning_effort
    if reasoning_summary is not None:
        cur["reasoning_summary"] = reasoning_summary
    if inherit_main is not None:
        cur["inherit_main"] = bool(inherit_main)
    providers[slot] = ProviderSlotConfig.from_dict(cur).to_dict()
    state["providers"] = providers
    state["updated_at"] = utc_now()
    save_project_state(root, state)
    return {"slot": slot, "config": providers[slot]}


class AutonomousResearchRunner:
    """Executes multi-turn, fault-tolerant autonomous mathematical research turns."""

    def __init__(
        self,
        project_dir: str | Path,
        *,
        knowledge_dir: str | Path | None = None,
        session_id: str | None = None,
        allow_network_literature: bool = True,
    ) -> None:
        self.project_dir = Path(project_dir).resolve()
        self.log_store = ResearchLogStore(self.project_dir)
        self.state = load_project_state(self.project_dir)
        if not self.state:
            init_research_project(self.project_dir)
            self.state = load_project_state(self.project_dir)

        k_dir = Path(knowledge_dir).resolve() if knowledge_dir else (self.project_dir.parent / "_knowledge")
        self.knowledge_store = GlobalKnowledgeStore(k_dir)
        self.router = ThreeSlotProviderRouter.from_dict(self.state.get("providers"))
        self.stagnation = MathematicalStagnationMonitor.from_dict(self.state.get("stagnation"))

        exposure = dict(self.state.get("exposure") or {})
        self.skill_registry = SkillRegistry(
            self.project_dir,
            skills_include=exposure.get("skills_include") or (),
            skills_exclude=exposure.get("skills_exclude") or (),
        )
        ver_cfg = dict(self.state.get("verification") or {})
        self.funnel = VerificationFunnel(
            log_store=self.log_store,
            stagnation=self.stagnation,
            router=self.router,
            dimension_review_count=int(ver_cfg.get("dimension_review_count", 1) or 1),
            formal_dir=self.state.get("formal_dir"),
        )
        self.session_id = session_id or _new_session_id()
        self.archive = SessionArchive(self.project_dir, self.session_id)
        ctx_cfg = dict(self.state.get("context") or {})
        self.max_inline_tool_chars = int(ctx_cfg.get("max_inline_tool_chars", 2400) or 2400)
        self.context_manager = ContextBudgetManager(
            max_context_tokens=int(ctx_cfg.get("max_context_tokens", 48000) or 48000),
            protected_tail_messages=int(ctx_cfg.get("protected_tail_messages", 10) or 10),
            router=self.router,
        )

        from pathweaver.research.autonomous.tools import ResearchToolSuite

        self.tools = ResearchToolSuite(
            project_dir=self.project_dir,
            project_state=self.state,
            log_store=self.log_store,
            knowledge_store=self.knowledge_store,
            skill_registry=self.skill_registry,
            stagnation=self.stagnation,
            funnel=self.funnel,
            archive=self.archive,
            router=self.router,
            tools_include=exposure.get("tools_include") or (),
            tools_exclude=exposure.get("tools_exclude") or (),
            allow_network_literature=allow_network_literature,
        )

    def build_frozen_system_prompt(self) -> str:
        """Strictly stable system prefix for maximum Prefix Cache hit rate."""
        rules_path = self.project_dir / "rules.md"
        rules = rules_path.read_text(encoding="utf-8", errors="replace").strip()[:2000] if rules_path.is_file() else ""
        parts = [
            FROZEN_RESEARCH_SYSTEM_PROMPT.strip(),
            self.skill_registry.render_index(),
        ]
        if rules:
            parts.append("Project Rules:\n" + rules)
        return "\n\n".join(parts)

    def build_runtime_packet(self) -> str:
        """Compact, bounded dynamic runtime packet injected in the turn user message."""
        stage = str(self.state.get("stage") or "problem_design")
        gate_ok, gate_msg = can_enter_problem_solving(self.state)
        recent = self.log_store.records()[-4:]
        recent_lines = [
            f"- [{r.get('type')}] {r.get('title')}: {str(r.get('summary') or '')[:200]}"
            for r in recent
        ] or ["- (no records yet)"]
        query = " ".join(
            str(self.state.get(k) or "")
            for k in ("current_claim", "current_focus", "blocker", "next_action")
        ).strip()
        slices = self.log_store.search(query=query, limit=3, char_budget=600) if query else []
        slice_lines = [
            f"- [{s['type']}] {s['title']} (tier={s['verification_tier']}): {s['slice'][:450]}"
            for s in slices
        ] or ["- (none)"]
        problem_excerpt = str(self.state.get("active_problem") or "(none yet)")[:1800]
        return "\n".join([
            "## PathWeaver Research Runtime Packet",
            f"- Project: `{self.state.get('project_slug')}` | Session: `{self.session_id}`",
            f"- Stage: `{stage}` | Stage-2 Gate: `{gate_ok}` ({gate_msg})",
            f"- Current focus: {self.state.get('current_focus') or '(unset)'}",
            f"- Current claim: {self.state.get('current_claim') or '(none)'}",
            f"- Blocker: {self.state.get('blocker') or '(none)'}",
            f"- Next action: {self.state.get('next_action') or '(none)'}",
            "",
            self.stagnation.format_prompt_block(),
            "",
            "### Active Problem Excerpt",
            problem_excerpt,
            "",
            "### Recent Research Log Entries",
            *recent_lines,
            "",
            "### Relevant Indexed Memory Slices",
            *slice_lines,
        ])

    def build_continuation_prompt(self, policy: Mapping[str, Any]) -> str:
        action = str(policy.get("action") or "continue")
        reason = str(policy.get("reason") or "")
        lines = [
            self.build_runtime_packet(),
            "",
            "## Autonomous Turn Contract",
            "- Execute ONE concrete, high-leverage mathematical move using your tools (probe, literature scan, decompose, refute, prove, verify, or consolidate).",
            "- Do NOT merely summarize prior state.",
            "- Finish by calling `commit_turn`.",
        ]
        if action == "consolidate":
            lines.extend([
                "",
                f"MANDATORY CONSOLIDATION TURN (reason: {reason}):",
                "- Load `$research-consolidation`, compress progress into `workspace/blueprint.md`, shrink any soft blocker into a small local check, and commit.",
            ])
        elif action in {"strengthening", "cross_domain_explore"}:
            lines.extend([
                "",
                f"MANDATORY STRUCTURAL PIVOT (`{action}`, reason: {reason}):",
                f"- Load `${'cross-domain-explore' if action == 'cross_domain_explore' else 'strengthening-agent'}`.",
                "- Abandon the blacklisted ansatz family. Propose an orthogonal mathematical mechanism and test it with L0 probes before writing any proof.",
            ])
        return "\n".join(lines)

    def _sync_usage_and_save(self) -> None:
        persisted = dict(self.state.get("usage_totals") or {})
        for slot, stats in self.router.usage_totals.items():
            cur = dict(persisted.get(slot) or {"calls": 0, "input_tokens": 0, "cached_input_tokens": 0, "output_tokens": 0, "reasoning_tokens": 0})
            for k in ("calls", "input_tokens", "cached_input_tokens", "output_tokens", "reasoning_tokens"):
                cur[k] = int(cur.get(k, 0)) + int(stats.get(k, 0))
                stats[k] = 0
            persisted[slot] = cur
        self.state["usage_totals"] = persisted
        self.state["stagnation"] = self.stagnation.to_dict()
        self.state["updated_at"] = utc_now()
        save_project_state(self.project_dir, self.state)

    def _run_one_turn(
        self,
        *,
        system_prompt: str,
        user_prompt: str,
        max_tool_rounds: int = 8,
    ) -> dict[str, Any]:
        tool_schemas = self.tools.tool_schemas()
        history = self.archive.load_messages()
        user_msg = {"role": "user", "content": user_prompt}
        self.archive.append_message(user_msg)
        history.append(user_msg)

        compacted, pressure = self.context_manager.compact_if_needed(
            archive=self.archive,
            system_prompt=system_prompt,
            messages=history,
            tool_schemas=tool_schemas,
        )

        final_text = ""
        tool_invocations: list[dict[str, Any]] = []
        committed = False

        for _round in range(max(1, int(max_tool_rounds))):
            resp = self.router.generate(
                slot="main",
                system_prompt=system_prompt,
                messages=compacted,
                tools=tool_schemas,
            )
            assistant_msg: dict[str, Any] = {"role": "assistant", "content": resp.text}
            if resp.tool_calls:
                assistant_msg["tool_calls"] = resp.tool_calls
            self.archive.append_message(assistant_msg)
            compacted.append(assistant_msg)
            final_text = resp.text

            if not resp.tool_calls:
                break

            for tc in resp.tool_calls:
                fn = tc.get("function") or {}
                t_name = str(fn.get("name") or "")
                t_args_raw = fn.get("arguments") or "{}"
                if t_name == "commit_turn":
                    committed = True
                result = self.tools.dispatch(t_name, t_args_raw)
                parsed_args = json.loads(t_args_raw) if isinstance(t_args_raw, str) and t_args_raw.strip().startswith("{") else {}
                recorded = self.archive.record_tool_event(
                    tool_name=t_name,
                    arguments=parsed_args if isinstance(parsed_args, Mapping) else {},
                    result=result,
                    max_inline_chars=self.max_inline_tool_chars,
                )
                tool_invocations.append({"tool": t_name, "event_id": recorded["event_id"], "archived": bool(recorded["archived_path"])})
                tool_msg = {
                    "role": "tool",
                    "tool_call_id": str(tc.get("id") or recorded["event_id"]),
                    "name": t_name,
                    "content": recorded["inline_text"],
                }
                self.archive.append_message(tool_msg)
                compacted.append(tool_msg)

        if not committed:
            # Ensure stagnation monitor advances cleanly even if model forgot explicit commit_turn.
            self.tools.dispatch("commit_turn", {
                "summary": (final_text or "Completed tool turn")[:400],
                "ansatz_family": self.stagnation.active_family,
                "outcome_kind": "progress",
            })

        self._archive_turn_async_summary(final_text=final_text, tool_invocations=tool_invocations)
        self._sync_usage_and_save()
        return {
            "session_id": self.session_id,
            "stage": self.state.get("stage"),
            "assistant_text": final_text,
            "tool_calls": tool_invocations,
            "context_pressure": pressure,
        }

    def _archive_turn_async_summary(
        self,
        *,
        final_text: str,
        tool_invocations: Sequence[Mapping[str, Any]],
    ) -> None:
        """Archive notable turn outputs into research_log via the cheap `archival` slot when needed."""
        if not final_text.strip() or len(final_text.strip()) < 160:
            return
        if any(t.get("tool") in {"record_research_artifact", "record_failed_path", "record_counterexample", "store_verified_conclusion"} for t in tool_invocations):
            return
        summary = final_text.strip().splitlines()[0][:280]
        if self.router.is_slot_live("archival"):
            try:
                resp = self.router.generate(
                    slot="archival",
                    system_prompt="Summarize the mathematical outcome of this research turn in 2 concise sentences (preserve exact numbers/exponents/verdicts).",
                    messages=[{"role": "user", "content": final_text[:6000]}],
                )
                if resp.text.strip():
                    summary = resp.text.strip()[:400]
            except Exception:
                pass
        self.log_store.append(
            record_type="research_note",
            title=f"Turn {self.stagnation.iteration_count} Note ({self.state.get('stage')})",
            summary=summary,
            content=final_text[:4000],
            ansatz_family=self.stagnation.active_family,
            tags=["turn_archive", self.session_id],
        )

    def run(
        self,
        initial_prompt: str,
        *,
        max_iterations: int = 1,
        max_tool_rounds: int = 8,
    ) -> dict[str, Any]:
        """Run 1..N autonomous research turns with Moonshine-grade autopilot stability and reporting."""
        if not self.router.is_slot_live("main"):
            return {
                "status": "offline",
                "reason": "Main provider slot is offline. Configure via `pathweaver research provider <dir> --target main ...`.",
                "project_dir": str(self.project_dir),
                "stage": self.state.get("stage"),
                "runtime_packet": self.build_runtime_packet(),
            }

        system_prompt = self.build_frozen_system_prompt()
        turns: list[dict[str, Any]] = []
        stop_reason = "iteration_limit"

        for idx in range(max(1, int(max_iterations))):
            if idx == 0:
                prompt = f"{self.build_runtime_packet()}\n\n## User Instruction\n{initial_prompt.strip()}"
            else:
                counts = self.log_store.counts_by_type()
                policy = self.stagnation.autopilot_policy(
                    blocker=str(self.state.get("blocker") or ""),
                    open_questions_count=counts.get("research_note", 0),
                    failed_paths_count=counts.get("failed_path", 0),
                    final_verified=bool(self.state.get("final_verified", False)),
                )
                if policy.get("should_stop"):
                    stop_reason = str(policy.get("reason") or policy.get("action"))
                    break
                prompt = self.build_continuation_prompt(policy)

            try:
                turn_res = self._run_one_turn(
                    system_prompt=system_prompt,
                    user_prompt=prompt,
                    max_tool_rounds=max_tool_rounds,
                )
                turns.append(turn_res)
            except Exception as exc:
                self._sync_usage_and_save()
                stop_reason = f"provider_error: {type(exc).__name__}: {exc}"
                break

            if bool(self.state.get("final_verified", False)):
                stop_reason = "final_verification_passed"
                break

        report_info = None
        if stop_reason == "final_verification_passed":
            report_info = self.generate_incremental_report()

        return {
            "status": "completed" if stop_reason in {"iteration_limit", "final_verification_passed"} else "paused",
            "stop_reason": stop_reason,
            "session_id": self.session_id,
            "turns_executed": len(turns),
            "stage": self.state.get("stage"),
            "blocked_families": sorted(self.stagnation.blocked_families.keys()),
            "report": report_info,
            "last_turn": turns[-1] if turns else None,
        }

    def generate_incremental_report(self) -> dict[str, Any]:
        """Generate a non-overwriting incremental Markdown research report continuing from the prior report."""
        reports_dir = self.project_dir / "reports"
        reports_dir.mkdir(parents=True, exist_ok=True)
        all_records = self.log_store.records()
        offset = max(0, int(self.state.get("pending_report_log_offset", 0) or 0))
        pending = all_records[offset:]
        prev_rel = str(self.state.get("latest_report_path") or "")
        prev_excerpt = ""
        if prev_rel and (self.project_dir / prev_rel).is_file():
            prev_excerpt = (self.project_dir / prev_rel).read_text(encoding="utf-8", errors="replace")[:3500]

        stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S")
        report_path = reports_dir / f"report-{stamp}.md"
        idx = 1
        while report_path.exists():
            report_path = reports_dir / f"report-{stamp}-{idx}.md"
            idx += 1

        counts = self.log_store.counts_by_type()
        verified = [r for r in pending if r.get("type") in {"verified_conclusion", "project_result"}]
        failed = [r for r in pending if r.get("type") in {"failed_path", "counterexample"}]
        notes = [r for r in pending if r.get("type") not in {"verified_conclusion", "project_result", "failed_path", "counterexample"}]

        body_lines = [
            f"# Research Progress Report — `{self.state.get('project_slug')}`",
            "",
            f"- Generated: {utc_now()}",
            f"- Stage: `{self.state.get('stage')}` | Final Verified: `{bool(self.state.get('final_verified'))}`",
            f"- Best leading exponents: upper=`{self.stagnation.best_upper_exponent}`, lower=`{self.stagnation.best_lower_exponent}`",
            f"- Pending window records: `{len(pending)}` (total `{len(all_records)}`, breakdown `{json.dumps(counts)}`)",
            f"- Usage totals: `{json.dumps(self.state.get('usage_totals') or {}, ensure_ascii=False)}`",
            "",
        ]
        if prev_rel:
            body_lines.extend([
                f"## Continuation From Prior Report (`{prev_rel}`)",
                "",
                prev_excerpt[:1500].strip() or "(empty)",
                "",
            ])
        body_lines.extend([
            "## Active Problem",
            "",
            str(self.state.get("active_problem") or "(none)")[:2400],
            "",
            "## Structurally Blocked Ansatz Families",
            "",
            *(
                [f"- `{fam}`: {reason}" for fam, reason in sorted(self.stagnation.blocked_families.items())]
                or ["- (none)"]
            ),
            "",
            "## Verified Conclusions & Results (This Window)",
            "",
            *(
                [f"- **[{r['type']}] {r['title']}** (`{r.get('verification_tier')}`): {r['summary']}" for r in verified]
                or ["- (none in this window)"]
            ),
            "",
            "## Failed Paths & Counterexamples (This Window)",
            "",
            *(
                [f"- **[{r['type']}] {r['title']}**: {r['summary']}" for r in failed]
                or ["- (none in this window)"]
            ),
            "",
            "## Notes, Reviews & Next Actions",
            "",
            f"- Next action: {self.state.get('next_action') or '(unset)'}",
            f"- Blocker: {self.state.get('blocker') or '(none)'}",
            *[f"- [{r['type']}] {r['title']}: {r['summary'][:200]}" for r in notes[-12:]],
            "",
        ])

        report_text = "\n".join(body_lines)
        if self.router.is_slot_live("archival") and pending:
            try:
                polished = self.router.generate(
                    slot="archival",
                    system_prompt="Polish this incremental mathematical research report into crisp, publication-grade Markdown without inventing any claim, theorem, or number not present in the source.",
                    messages=[{"role": "user", "content": report_text[:18000]}],
                )
                if polished.text.strip():
                    report_text = polished.text.strip() + "\n"
            except Exception:
                pass

        report_path.write_text(report_text, encoding="utf-8", newline="\n")
        rel = report_path.relative_to(self.project_dir).as_posix()
        self.state["pending_report_log_offset"] = len(all_records)
        self.state["latest_report_path"] = rel
        self._sync_usage_and_save()
        return {"report_path": str(report_path), "relative_path": rel, "records_covered": len(pending)}
