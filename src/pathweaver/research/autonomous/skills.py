"""Progressive-disclosure skill registry for PathWeaver autonomous mathematical research.

Only compact `slug: usage_hint` lines enter the frozen system prefix (protecting Prefix Cache);
full methodological manuals are loaded on demand via `load_skill_definition`, and new project
skills can be created via `create_skill`.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
import re
from typing import Any


@dataclass(frozen=True)
class ResearchSkill:
    slug: str
    title: str
    stage: str
    usage_hint: str
    allowed_tools: tuple[str, ...]
    body: str
    source: str = "builtin"


BUILTIN_SKILLS: tuple[ResearchSkill, ...] = (
    ResearchSkill(
        slug="literature-survey",
        title="Literature Survey & Known-Frontier Check",
        stage="problem_design",
        usage_hint="Check known exponents, prior constructions, and local references BEFORE committing to an attack route.",
        allowed_tools=("literature_search", "query_memory", "read_workspace_file"),
        body="""# Literature Survey

1. Query `literature_search` (arXiv / web / local references) and `query_memory` for the target problem and adjacent formulations.
2. Record exact best-known upper bounds, lower bounds, and structural mechanisms (including what bottleneck pins each exponent).
3. Explicitly separate known prior art from candidate novel claims. Never rediscover a known bound without knowing its exact exponent.
""",
    ),
    ResearchSkill(
        slug="cross-domain-explore",
        title="Cross-Domain Structural Exploration",
        stage="problem_design",
        usage_hint="Import orthogonal tools/structures from adjacent fields when the current ansatz hits a structural barrier.",
        allowed_tools=("literature_search", "query_memory", "run_python_script"),
        body="""# Cross-Domain Explore

1. State the exact quantitative bottleneck locking the current family (e.g., tradeoff $T/\\sqrt{D}$ vs $D$ locking exponent $2/3$, or single-color-class 3-AP reduction locking Kelley-Meka).
2. Identify 2-3 adjacent mathematical areas with genuinely different invariants (e.g., spectral hypergraph coloring, locally decodable/extracting codes, higher-order Fourier/Gowers norms, expander lifts, polynomial method over non-abelian/coupled structures).
3. For each candidate transfer, compute a 1-page dimensional/exponent check BEFORE writing any long proof: can the mechanism strictly improve the leading exponent or decouple the known barrier?
""",
    ),
    ResearchSkill(
        slug="problem-generator",
        title="Conjecture & Research Problem Generator",
        stage="problem_design",
        usage_hint="Distill novel, concrete, solvable conjectures or intermediate structural theorems from a hard open problem.",
        allowed_tools=("query_memory", "literature_search", "run_python_script"),
        body="""# Problem Generator

1. Avoid colliding head-on with an unbreakable cliff without stepping stones; formulate 2-3 sharp candidate targets:
   - Track A (Main breakthrough): a concrete mechanism that strictly improves the leading exponent or couples all color classes.
   - Track B (Derived conjecture / classification): an independent, publishable conjecture or structural dichotomy distilled from verified local obstructions.
2. Give exact quantifiers, assumptions, falsification tests, and how each target differs from known results.
3. Submit the strongest candidate to `assess_problem_quality`.
""",
    ),
    ResearchSkill(
        slug="quality-assessor",
        title="Problem & Route Quality Gate",
        stage="problem_design",
        usage_hint="Mandatory Stage-1 gate: score Impact (40%), Feasibility (25%), Novelty (20%), Richness (15%) and veto spin/spec-hacking.",
        allowed_tools=("assess_problem_quality", "query_memory"),
        body="""# Quality Assessor

1. Restate the active target, declared ansatz family, and expected leading exponent / structural novelty.
2. Call `assess_problem_quality` once for the candidate governing Stage-1 -> Stage-2 transition.
3. Hard vetoes enforced automatically:
   - Polylog-polishing inside an already-locked leading exponent (no exponent improvement).
   - Re-entering a structurally blocked ansatz family without a new reduction.
   - Tautological/spec-hacking encodings (e.g., exponential sums encoding min_G X(G)).
   - Restricted-model lower bounds masquerading as general bounds without a reverse reduction.
""",
    ),
    ResearchSkill(
        slug="problem-refiner",
        title="Problem Refiner",
        stage="problem_design",
        usage_hint="Tighten hypotheses, fix quantifier leaks, or pivot scope after a quality-gate rejection or counterexample.",
        allowed_tools=("query_memory", "run_l0_probe", "run_python_script"),
        body="""# Problem Refiner

1. Diagnose the exact weakness flagged by `assess_problem_quality` or an L0 counterexample.
2. Produce a sharper, non-trivial formulation preserving mathematical value while removing ambiguity or vacuity.
3. Preserve rejected variants in `failed_path` so future turns never repeat them.
""",
    ),
    ResearchSkill(
        slug="construct-toy-examples",
        title="Toy Examples & Small-Scale Numerical Probing",
        stage="both",
        usage_hint="Test small-N instances, finite groups, or spectral quantities in Python BEFORE writing long prose proofs.",
        allowed_tools=("run_python_script", "run_l0_probe"),
        body="""# Construct Toy Examples

1. Write a short, deterministic Python script via `run_python_script` to inspect the conjecture on small parameters (e.g. N <= 64, small prime fields, cyclic groups).
2. Measure the exact empirical scaling or spectral invariant (e.g., -lambda_min(H_0), collision density, Fourier mass).
3. Report concrete numbers and whether they support, falsify, or sharpen the conjecture.
""",
    ),
    ResearchSkill(
        slug="construct-counterexamples",
        title="Fast Adversarial Counterexample Search",
        stage="problem_solving",
        usage_hint="Actively try to BREAK the current lemma/conjecture via L0 probes or Python search before proving or formalizing it.",
        allowed_tools=("run_l0_probe", "run_python_script", "record_counterexample"),
        body="""# Construct Counterexamples

1. Treat every unverified lemma as guilty until tested.
2. Probe boundary cases, dropped hypotheses (e.g., sets with large moments but containing 3-APs), small fields, and randomized/SAT constructions via `run_l0_probe` and `run_python_script`.
3. If refuted, immediately call `record_counterexample` with a reproducible witness and stop investing in that branch.
""",
    ),
    ResearchSkill(
        slug="propose-subgoal-decomposition",
        title="Subgoal & Dependency Blueprint Decomposition",
        stage="problem_solving",
        usage_hint="Split a hard target into explicit lemmas with checkable assumptions and identify the single riskiest bottleneck first.",
        allowed_tools=("query_memory", "write_workspace_file"),
        body="""# Propose Subgoal Decomposition

1. Decompose the target into 3-5 explicit subgoals with clear interfaces and dependencies.
2. Mark the SINGLE highest-risk subgoal (the one most likely to be false or require a new idea) and attack/probe IT FIRST instead of proving easy boilerplate lemmas.
3. Never hide the hard step inside an unspecified subgoal.
""",
    ),
    ResearchSkill(
        slug="identify-key-failures",
        title="Failure Root-Cause Diagnosis (Technical vs Structural)",
        stage="problem_solving",
        usage_hint="Classify failed attempts as technical (repairable) vs structural (family dead -> blacklist & pivot).",
        allowed_tools=("query_memory", "record_failed_path"),
        body="""# Identify Key Failures

1. Gather recent failed paths, counterexamples, and verifier rejections via `query_memory`.
2. Classify each failure strictly:
   - `technical_failure`: fixable local error (constant, missing hypothesis, algebra slip).
   - `structural_failure`: the ansatz/method itself cannot cross the target barrier (e.g., single-class 3-AP-free cannot beat Kelley-Meka; single-shell T/sqrt(D) vs D locks 2/3).
3. On `structural_failure`, call `record_failed_path` with `failure_kind="structural"` and blacklist the ansatz family so the system pivots instead of farming micro-variants.
""",
    ),
    ResearchSkill(
        slug="strengthening-agent",
        title="Strengthening & Strategic Pivot",
        stage="problem_solving",
        usage_hint="Triggered after repeated failures (>=3 correction attempts or structural barrier): change assumptions, couple global structure, or pivot branch.",
        allowed_tools=("query_memory", "literature_search", "run_python_script"),
        body="""# Strengthening Agent

1. Inspect the recorded structural obstruction.
2. Ask: what hidden symmetry or unused global constraint was discarded? (E.g., moving from single-color-class density to all-color-class coupled Gram/hypergraph energy.)
3. Propose a materially different theorem statement or mechanism, test it with L0 probes, and re-submit through `assess_problem_quality`.
""",
    ),
    ResearchSkill(
        slug="verify-overall",
        title="3-Dimension Pessimistic Verification (L2 Gate)",
        stage="problem_solving",
        usage_hint="Run independent Assumption + Computation + Logic pessimistic verification before accepting or formalizing any core claim.",
        allowed_tools=("verify_overall", "verify_correctness_assumption", "verify_correctness_computation", "verify_correctness_logic"),
        body="""# Verify Overall (L2 Gate)

1. Formulate the claim as a complete standalone statement with all quantifiers, domains, and parameter ranges.
2. Call `verify_overall` (with `scope="intermediate"` for lemmas or `scope="final"` for project-level deliverables).
3. Under pessimistic semantics, ANY error, gap, hidden assumption, or inconclusive verdict fails the check -> route to `proof-corrector` or `identify-key-failures`.
""",
    ),
    ResearchSkill(
        slug="lean-formalize",
        title="Selective Lean 4 Formalization (L3 Gate)",
        stage="problem_solving",
        usage_hint="Formalize ONLY L0-L2 verified core breakthroughs or high-reuse infrastructure lemmas in Lean 4.",
        allowed_tools=("lean_check_claim", "read_workspace_file", "write_workspace_file"),
        body="""# Selective Lean 4 Formalization (L3 Gate)

1. Do NOT waste Lean formalization effort on transitional polylog-polishing variants.
2. Confirm the claim passed L0 probes and L2 `verify_overall` first.
3. Call `lean_check_claim` to invoke PathWeaver's statement-locked Lean 4 kernel (`#print axioms` audit + Apollo repair).
""",
    ),
    ResearchSkill(
        slug="record-novelty",
        title="Novelty Extraction & Publishable Contribution Audit",
        stage="both",
        usage_hint="Deconstruct a verified branch against closest literature to isolate genuinely new concepts, methods, or theorems.",
        allowed_tools=("literature_search", "query_memory", "store_verified_conclusion"),
        body="""# Record Novelty

1. Compare the verified result point-by-point against the closest known papers (exponents, hypotheses, proof tools, structural invariants).
2. Classify novelty conservatively: new concept, new method/reduction, new sharp threshold, or new conjecture family.
3. Promote verified reusable conclusions via `store_verified_conclusion`.
""",
    ),
    ResearchSkill(
        slug="research-consolidation",
        title="Long-Run State Consolidation & Branch Pruning",
        stage="both",
        usage_hint="Mandatory periodic/stagnation synthesis: compress state, prune dead branches, and set one sharp next move.",
        allowed_tools=("query_memory", "write_workspace_file", "commit_turn"),
        body="""# Research Consolidation

1. Summarize: (a) active problem, (b) L2/L3 verified pieces, (c) structurally blocked families to NEVER revisit, (d) single highest-leverage next step.
2. Update `workspace/blueprint.md` concisely and commit state via `commit_turn`.
3. Do NOT open a speculative new branch during consolidation unless it directly resolves the current blocker.
""",
    ),
)

_FRONTMATTER_RE = re.compile(r"^---\s*\n(.*?)\n---\s*\n(.*)$", re.DOTALL)


def _parse_markdown_skill(path: Path) -> ResearchSkill | None:
    raw = path.read_text(encoding="utf-8", errors="replace").strip()
    if not raw:
        return None
    slug = path.parent.name if path.name.lower() == "skill.md" else path.stem
    title = slug.replace("-", " ").title()
    stage = "both"
    usage_hint = ""
    allowed_tools: tuple[str, ...] = ()
    body = raw

    match = _FRONTMATTER_RE.match(raw)
    if match:
        header, body = match.group(1), match.group(2).strip()
        for line in header.splitlines():
            if ":" not in line:
                continue
            key, val = line.split(":", 1)
            k = key.strip().lower()
            v = val.strip().strip('"').strip("'")
            if k == "name" and v:
                slug = v
            elif k == "title" and v:
                title = v
            elif k == "stage" and v:
                stage = v
            elif k in {"description", "usage_hint", "usage-hint"} and v:
                usage_hint = v
            elif k in {"allowed-tools", "allowed_tools"} and v:
                allowed_tools = tuple(tok for tok in re.split(r"[,\s]+", v) if tok)

    if not usage_hint:
        for line in body.splitlines():
            clean = line.strip().lstrip("-*# ").strip()
            if clean and not clean.lower().startswith(("usage hint", "summary")):
                usage_hint = clean[:180]
                break

    return ResearchSkill(
        slug=slug,
        title=title,
        stage=stage,
        usage_hint=usage_hint or title,
        allowed_tools=allowed_tools,
        body=body,
        source=str(path),
    )


class SkillRegistry:
    """Manages builtin + project-installed Markdown skills with exposure filtering."""

    def __init__(
        self,
        project_dir: str | Path,
        *,
        skills_include: Sequence[str] = (),
        skills_exclude: Sequence[str] = (),
    ) -> None:
        self.project_dir = Path(project_dir).resolve()
        self.skills_dir = self.project_dir / "skills"
        self.skills_dir.mkdir(parents=True, exist_ok=True)
        self.skills_include = frozenset(str(s).strip() for s in skills_include if str(s).strip())
        self.skills_exclude = frozenset(str(s).strip() for s in skills_exclude if str(s).strip())

    def _discover_all(self) -> dict[str, ResearchSkill]:
        catalog: dict[str, ResearchSkill] = {skill.slug: skill for skill in BUILTIN_SKILLS}
        if self.skills_dir.is_dir():
            for path in sorted(self.skills_dir.rglob("*.md")):
                parsed = _parse_markdown_skill(path)
                if parsed is not None:
                    catalog[parsed.slug] = parsed
        return catalog

    def list_skills(self, *, stage: str | None = None) -> list[ResearchSkill]:
        catalog = self._discover_all()
        items: list[ResearchSkill] = []
        for slug in sorted(catalog):
            if self.skills_include and slug not in self.skills_include:
                continue
            if slug in self.skills_exclude:
                continue
            skill = catalog[slug]
            if stage and skill.stage not in {stage, "both"}:
                continue
            items.append(skill)
        return items

    def get(self, slug: str) -> ResearchSkill | None:
        clean = str(slug or "").strip().lstrip("$")
        for skill in self.list_skills():
            if skill.slug == clean:
                return skill
        return None

    def render_index(self, *, stage: str | None = None) -> str:
        lines = [
            "Available Skills (progressive disclosure — call `load_skill_definition(slug)` before executing a nontrivial step):"
        ]
        for skill in self.list_skills(stage=stage):
            lines.append(f"- `${skill.slug}` [{skill.stage}]: {skill.usage_hint}")
        return "\n".join(lines)

    def create_skill(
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
        clean_slug = re.sub(r"[^a-z0-9_-]+", "-", str(slug or "").strip().lower()).strip("-")
        if not clean_slug:
            raise ValueError("Skill slug must be nonempty")
        target = self.skills_dir / clean_slug / "SKILL.md"
        if target.exists() and not overwrite:
            raise FileExistsError(f"Skill already exists: {clean_slug}")
        target.parent.mkdir(parents=True, exist_ok=True)
        tools_str = " ".join(str(t).strip() for t in allowed_tools if str(t).strip())
        content = (
            "---\n"
            f"name: {clean_slug}\n"
            f"title: {str(title).strip()}\n"
            f"stage: {str(stage).strip() or 'both'}\n"
            f"description: {str(usage_hint).strip()}\n"
            f"allowed-tools: {tools_str}\n"
            "---\n\n"
            f"{str(body).strip()}\n"
        )
        target.write_text(content, encoding="utf-8", newline="\n")
        return {"slug": clean_slug, "path": str(target), "created": True}
