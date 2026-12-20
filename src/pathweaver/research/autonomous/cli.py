"""CLI subcommands for `pathweaver research`: Moonshine-inspired autonomous loop + PathWeaver verification."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from pathweaver.core.contracts import read_json
from pathweaver.research.autonomous.loop import (
    AutonomousResearchRunner,
    configure_project_provider,
    init_research_project,
)
from pathweaver.research.autonomous.quality_and_funnel import assess_problem_quality, can_enter_problem_solving
from pathweaver.research.autonomous.research_log import ResearchLogStore, load_project_state
from pathweaver.research.autonomous.skills import SkillRegistry
from pathweaver.research.autonomous.stagnation import MathematicalStagnationMonitor
from pathweaver.research.blueprint import probe_and_dispatch_conjectures
from pathweaver.research.probe_callbacks import default_probe_callbacks


def add_research_parser(subparsers: Any) -> None:
    rp = subparsers.add_parser(
        "research",
        help="Autonomous mathematical research workspace (dual-stage gates, 7-type log, 4-tier verification, 3-slot routing)",
    )
    rsub = rp.add_subparsers(dest="research_command", required=True)

    p_init = rsub.add_parser("init", help="Initialize a persistent research project workspace")
    p_init.add_argument("project_dir")
    p_init.add_argument("--slug", default="")
    p_init.add_argument("--preset", default="", help="Optional built-in preset (e.g. jsp158)")
    p_init.add_argument("--problem-file", default="")
    p_init.add_argument("--problem", default="")
    p_init.add_argument("--claims", default="", help="Optional ClaimLedger JSON to migrate into typed research_log")
    p_init.add_argument("--formal-dir", default="", help="Optional Lean 4 formal/ directory for L3 verification")

    p_stat = rsub.add_parser("status", help="Inspect stage, blocked families, exponents, memory counts, and token usage")
    p_stat.add_argument("project_dir")

    p_prov = rsub.add_parser("provider", help="Configure main / verification / archival model slots")
    p_prov.add_argument("project_dir")
    p_prov.add_argument("--target", choices=("main", "verification", "archival"), default="main")
    p_prov.add_argument("--api-style", choices=("offline", "openai_compatible", "openai_responses", "azure_openai"), default=None)
    p_prov.add_argument("--endpoint", default=None)
    p_prov.add_argument("--model", default=None)
    p_prov.add_argument("--api-key-env", default=None)
    p_prov.add_argument("--reasoning-effort", default=None)
    p_prov.add_argument("--reasoning-summary", default=None)
    p_prov.add_argument("--inherit-main", action="store_true", default=None)
    p_prov.add_argument("--dedicated", action="store_true")
    p_prov.add_argument("--show", action="store_true")

    p_ask = rsub.add_parser("ask", help="Run 1..N autonomous research turns with tools, verification funnel, and autopilot")
    p_ask.add_argument("project_dir")
    p_ask.add_argument("prompt")
    p_ask.add_argument("--max-iterations", type=int, default=1)
    p_ask.add_argument("--max-tool-rounds", type=int, default=8)
    p_ask.add_argument("--session", default="")
    p_ask.add_argument("--no-web", action="store_true", help="Disable live arXiv/Tavily web literature search")

    p_assess = rsub.add_parser("assess", help="Run Stage-1 quality-assessor gate (preflight veto + weighted scoring)")
    p_assess.add_argument("project_dir")
    p_assess.add_argument("--problem", required=True)
    p_assess.add_argument("--ansatz", default="")
    p_assess.add_argument("--upper-exp", type=float, default=None)
    p_assess.add_argument("--lower-exp", type=float, default=None)
    p_assess.add_argument("--track", choices=("main_breakthrough", "derived_conjecture"), default="main_breakthrough")
    p_assess.add_argument("--escape-justification", default="")

    p_probe = rsub.add_parser("probe", help="Run zero-LLM-token L0 fast counterexample probes on a ClaimLedger bundle")
    p_probe.add_argument("claims_json")
    p_probe.add_argument("--task", default="jsp158_coloring")
    p_probe.add_argument("--output-dir", default="")

    p_mem = rsub.add_parser("memory", help="Query typed research_log or import a ClaimLedger JSON")
    p_mem.add_argument("project_dir")
    p_mem.add_argument("--query", default="")
    p_mem.add_argument("--type", action="append", dest="types", default=None)
    p_mem.add_argument("--limit", type=int, default=6)
    p_mem.add_argument("--import-claims", default="")

    p_sk = rsub.add_parser("skills", help="List available progressive-disclosure research skills or show one full manual")
    p_sk.add_argument("project_dir")
    p_sk.add_argument("--show", default="")

    p_rep = rsub.add_parser("report", help="Generate a non-overwriting incremental Markdown research report")
    p_rep.add_argument("project_dir")


def run_research_command(args: Any, parser: Any) -> None:
    cmd = args.research_command
    if cmd == "init":
        res = init_research_project(
            args.project_dir,
            project_slug=args.slug or None,
            problem_text=args.problem,
            problem_file=args.problem_file or None,
            preset=args.preset,
            claims_json=args.claims or None,
            formal_dir=args.formal_dir or None,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return

    if cmd == "status":
        root = Path(args.project_dir).resolve()
        state = load_project_state(root)
        log = ResearchLogStore(root)
        stag = MathematicalStagnationMonitor.from_dict(state.get("stagnation"))
        gate_ok, gate_msg = can_enter_problem_solving(state)
        print(json.dumps({
            "project_dir": str(root),
            "project_slug": state.get("project_slug"),
            "stage": state.get("stage"),
            "stage2_gate": {"passed": gate_ok, "reason": gate_msg},
            "best_upper_exponent": stag.best_upper_exponent,
            "best_lower_exponent": stag.best_lower_exponent,
            "active_family": stag.active_family,
            "blocked_families": stag.blocked_families,
            "record_counts": log.counts_by_type(),
            "verification_digests": len(log.verification_digests()),
            "usage_totals": state.get("usage_totals"),
            "latest_report_path": state.get("latest_report_path"),
        }, indent=2, ensure_ascii=False))
        return

    if cmd == "provider":
        root = Path(args.project_dir).resolve()
        if args.show:
            state = load_project_state(root)
            print(json.dumps(state.get("providers") or {}, indent=2, ensure_ascii=False))
            return
        inherit = False if args.dedicated else args.inherit_main
        res = configure_project_provider(
            root,
            target=args.target,
            api_style=args.api_style,
            endpoint=args.endpoint,
            model=args.model,
            api_key_env=args.api_key_env,
            reasoning_effort=args.reasoning_effort,
            reasoning_summary=args.reasoning_summary,
            inherit_main=inherit,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return

    if cmd == "ask":
        runner = AutonomousResearchRunner(
            args.project_dir,
            session_id=args.session or None,
            allow_network_literature=not bool(args.no_web),
        )
        res = runner.run(
            args.prompt,
            max_iterations=max(1, int(args.max_iterations)),
            max_tool_rounds=max(1, int(args.max_tool_rounds)),
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return

    if cmd == "assess":
        runner = AutonomousResearchRunner(args.project_dir)
        res = assess_problem_quality(
            problem=args.problem,
            context=runner.stagnation.format_prompt_block(),
            stagnation=runner.stagnation,
            router=runner.router,
            ansatz_family=args.ansatz,
            expected_upper_exponent=args.upper_exp,
            expected_lower_exponent=args.lower_exp,
            track=args.track,
            escape_justification=args.escape_justification,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return

    if cmd == "probe":
        bundle_path = Path(args.claims_json).resolve()
        bundle = read_json(bundle_path)
        out_dir = Path(args.output_dir).resolve() if args.output_dir else None
        res = probe_and_dispatch_conjectures(
            bundle,
            bundle_root=bundle_path.parent,
            output_dir=out_dir,
            probe_callbacks=default_probe_callbacks(args.task),
        )
        summary = {k: v for k, v in res.items() if k not in {"bundle", "instances"}}
        print(json.dumps(summary, indent=2, ensure_ascii=False))
        return

    if cmd == "memory":
        log = ResearchLogStore(args.project_dir)
        if args.import_claims:
            imported = log.import_claim_ledger(args.import_claims)
            print(json.dumps({"imported": imported, "counts": log.counts_by_type()}, indent=2, ensure_ascii=False))
            return
        hits = log.search(query=args.query, types=args.types, limit=args.limit)
        print(json.dumps({"count": len(hits), "records": hits}, indent=2, ensure_ascii=False))
        return

    if cmd == "skills":
        reg = SkillRegistry(args.project_dir)
        if args.show:
            skill = reg.get(args.show)
            if skill is None:
                parser.error(f"Unknown skill: {args.show}")
            print(skill.body)
            return
        print(reg.render_index())
        return

    if cmd == "report":
        runner = AutonomousResearchRunner(args.project_dir)
        res = runner.generate_incremental_report()
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return

    parser.error(f"Unsupported research subcommand: {cmd}")
