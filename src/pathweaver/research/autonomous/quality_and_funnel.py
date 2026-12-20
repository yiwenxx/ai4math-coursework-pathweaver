"""Stage-1 problem quality gate and 4-tier cost-ordered verification funnel (L0 -> L1 -> L2 -> L3).

Combines Moonshine's weighted quality assessment (Impact 40% / Feasibility 25% / Novelty 20% /
Richness 15%) and 3-dimension pessimistic verification (Assumption + Computation + Logic with
claim-hash caching) with PathWeaver's zero-LLM L0 probes and selective Lean 4 kernel gate (L3).
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
import json
from pathlib import Path
import re
from typing import Any

from pathweaver.research.autonomous.research_log import ResearchLogStore, stable_claim_hash
from pathweaver.research.autonomous.stagnation import MathematicalStagnationMonitor, normalize_family
from pathweaver.research.probe_callbacks import probe_small_coloring_claim

QUALITY_WEIGHTS: Mapping[str, float] = {
    "impact": 0.40,
    "feasibility": 0.25,
    "novelty": 0.20,
    "richness": 0.15,
}
QUALITY_PASS_THRESHOLD: float = 0.55

QUALITY_ASSESSMENT_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "review_status": {"type": "string", "enum": ["passed", "needs_refinement", "rejected"]},
        "impact": {"type": "number"},
        "feasibility": {"type": "number"},
        "novelty": {"type": "number"},
        "richness": {"type": "number"},
        "strengths": {"type": "array", "items": {"type": "string"}},
        "weaknesses": {"type": "array", "items": {"type": "string"}},
        "required_refinements": {"type": "array", "items": {"type": "string"}},
        "rationale": {"type": "string"},
        "confidence": {"type": "number"},
    },
    "required": [
        "review_status",
        "impact",
        "feasibility",
        "novelty",
        "richness",
        "strengths",
        "weaknesses",
        "required_refinements",
        "rationale",
        "confidence",
    ],
    "additionalProperties": False,
}

DIMENSION_REVIEW_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "verdict": {"type": "string", "enum": ["correct", "incorrect", "inconclusive"]},
        "errors": {"type": "array", "items": {"type": "string"}},
        "gaps": {"type": "array", "items": {"type": "string"}},
        "hidden_assumptions": {"type": "array", "items": {"type": "string"}},
        "repair_hints": {"type": "array", "items": {"type": "string"}},
        "summary": {"type": "string"},
    },
    "required": ["verdict", "errors", "gaps", "hidden_assumptions", "repair_hints", "summary"],
    "additionalProperties": False,
}

_TAUTOLOGY_MARKERS = (
    "2^{\\binom",
    "2^binom",
    "2^(n*(n-1)/2)",
    "sum over all graphs",
    "all 2^m graphs",
    "所有图求和",
    "高阶矩比值逼近极值",
)

_RESTRICTED_LOWER_MARKERS = (
    "restricted model",
    "selector lower bound",
    "parity fiber",
    "受限模型下界",
    "选择器下界",
    "循环数位下界",
)

_REVERSE_REDUCTION_MARKERS = (
    "reverse reduction",
    "arbitrary coloring",
    "general coloring",
    "反向归约",
    "任意合法着色",
)


def _clamp01(value: Any) -> float:
    try:
        num = float(value)
    except (TypeError, ValueError):
        return 0.0
    return max(0.0, min(1.0, num))


def _weighted_overall(scores: Mapping[str, float]) -> float:
    return round(sum(_clamp01(scores.get(k, 0.0)) * w for k, w in QUALITY_WEIGHTS.items()), 4)


def run_preflight_veto(
    *,
    problem: str,
    stagnation: MathematicalStagnationMonitor,
    ansatz_family: str = "",
    expected_upper_exponent: float | None = None,
    expected_lower_exponent: float | None = None,
    track: str = "main_breakthrough",
    escape_justification: str = "",
) -> list[str]:
    """Deterministic 0-token veto preventing obstruction farming, polylog polishing, and spec hacking."""
    vetoes: list[str] = []
    text = str(problem or "").strip()
    low = text.lower()
    fam = normalize_family(ansatz_family)

    if len(text) < 25:
        vetoes.append("Problem statement is too short/vague to evaluate rigorously.")

    # 1. Blocked ansatz family veto.
    if fam:
        blocked, reason = stagnation.is_family_blocked(fam)
        if blocked and not str(escape_justification or "").strip():
            vetoes.append(
                f"Blocked ansatz family `{fam}` ({reason}). Switch to an orthogonal family or supply an explicit escape_justification."
            )

    # 2. Polylog-polishing veto (for main_breakthrough track).
    if track != "derived_conjecture":
        if (
            expected_upper_exponent is not None
            and stagnation.best_upper_exponent is not None
            and float(expected_upper_exponent) >= stagnation.best_upper_exponent - stagnation.exponent_eps
        ):
            vetoes.append(
                f"Polylog-polishing veto: expected upper leading exponent {expected_upper_exponent} "
                f"does not strictly improve current best {stagnation.best_upper_exponent}."
            )
        if (
            expected_lower_exponent is not None
            and stagnation.best_lower_exponent is not None
            and float(expected_lower_exponent) <= stagnation.best_lower_exponent + stagnation.exponent_eps
        ):
            vetoes.append(
                f"Polylog-polishing veto: expected lower leading exponent {expected_lower_exponent} "
                f"does not strictly improve current best {stagnation.best_lower_exponent}."
            )

    # 3. Spec-hacking / tautological encoding veto.
    if any(m in low for m in _TAUTOLOGY_MARKERS):
        vetoes.append(
            "Spec-hacking veto: exponential-sum / high-order moment re-encoding preserves original extremal complexity without yielding asymptotic order."
        )

    # 4. Restricted-model lower bound without reverse reduction (unless explicitly track='derived_conjecture').
    if track != "derived_conjecture":
        if any(m in low for m in _RESTRICTED_LOWER_MARKERS) and not any(m in low for m in _REVERSE_REDUCTION_MARKERS):
            vetoes.append(
                "Unreduced restricted-model veto: restricted lower bound lacks a cost-preserving reverse reduction to general colorings. "
                "Either supply a reverse reduction or re-frame explicitly under track='derived_conjecture'."
            )

    return vetoes


def assess_problem_quality(
    *,
    problem: str,
    context: str,
    stagnation: MathematicalStagnationMonitor,
    router: Any = None,
    ansatz_family: str = "",
    expected_upper_exponent: float | None = None,
    expected_lower_exponent: float | None = None,
    track: str = "main_breakthrough",
    escape_justification: str = "",
) -> dict[str, Any]:
    """Run Stage-1 quality-assessor gate (0-token preflight veto + optional structured LLM review)."""
    vetoes = run_preflight_veto(
        problem=problem,
        stagnation=stagnation,
        ansatz_family=ansatz_family,
        expected_upper_exponent=expected_upper_exponent,
        expected_lower_exponent=expected_lower_exponent,
        track=track,
        escape_justification=escape_justification,
    )
    if vetoes:
        return {
            "tool": "assess_problem_quality",
            "passed": False,
            "review_status": "rejected",
            "preflight_vetoes": vetoes,
            "quality_scores": {"impact": 0.0, "feasibility": 0.0, "novelty": 0.0, "richness": 0.0, "overall": 0.0},
            "strengths": [],
            "weaknesses": vetoes,
            "required_refinements": [
                "Change ansatz family, strictly improve leading exponent, or re-frame as a standalone novel conjecture (`track='derived_conjecture'`)."
            ],
            "rationale": "Rejected by deterministic pre-flight anti-spin gate: " + " | ".join(vetoes),
            "confidence": 1.0,
            "metadata": {"skill_slug": "quality-assessor", "track": track, "ansatz_family": normalize_family(ansatz_family)},
        }

    # If a live verification provider is configured, run structured LLM assessment.
    if router is not None and router.is_slot_live("verification"):
        prompt = (
            "Evaluate this candidate mathematical research problem for Stage-1 -> Stage-2 admission.\n"
            "Score each dimension in [0, 1] using weights: impact 40%, feasibility 25%, novelty 20%, richness 15%.\n"
            "Pass ONLY if the target is mathematically precise, non-trivial, avoids polylog-polishing or tautological encodings, "
            "and is feasible enough to attack with concrete probes/proofs now.\n\n"
            f"Track: {track}\n"
            f"Declared ansatz family: {ansatz_family or '(unspecified)'}\n"
            f"Expected upper exponent: {expected_upper_exponent}\n"
            f"Expected lower exponent: {expected_lower_exponent}\n\n"
            f"Candidate Problem:\n{problem[:16000]}\n\n"
            f"Project Frontier & Context:\n{context[:12000]}\n"
        )
        try:
            payload = router.generate_structured(
                slot="verification",
                system_prompt="You are PathWeaver's strict `quality-assessor`. Return only valid JSON matching the schema.",
                messages=[{"role": "user", "content": prompt}],
                schema=QUALITY_ASSESSMENT_SCHEMA,
                schema_name="problem_quality_assessment",
            )
            scores = {
                "impact": _clamp01(payload.get("impact")),
                "feasibility": _clamp01(payload.get("feasibility")),
                "novelty": _clamp01(payload.get("novelty")),
                "richness": _clamp01(payload.get("richness")),
            }
            scores["overall"] = _weighted_overall(scores)
            status = str(payload.get("review_status") or "needs_refinement")
            passed = status == "passed" and scores["overall"] >= QUALITY_PASS_THRESHOLD
            return {
                "tool": "assess_problem_quality",
                "passed": passed,
                "review_status": "passed" if passed else status,
                "preflight_vetoes": [],
                "quality_scores": scores,
                "strengths": [str(x) for x in (payload.get("strengths") or ())][:8],
                "weaknesses": [str(x) for x in (payload.get("weaknesses") or ())][:8],
                "required_refinements": [str(x) for x in (payload.get("required_refinements") or ())][:8],
                "rationale": str(payload.get("rationale") or "")[:1800],
                "confidence": _clamp01(payload.get("confidence", 0.5)),
                "metadata": {"skill_slug": "quality-assessor", "track": track, "ansatz_family": normalize_family(ansatz_family)},
            }
        except Exception as exc:
            return {
                "tool": "assess_problem_quality",
                "passed": False,
                "review_status": "pending",
                "preflight_vetoes": [],
                "quality_scores": {"impact": 0.0, "feasibility": 0.0, "novelty": 0.0, "richness": 0.0, "overall": 0.0},
                "strengths": [],
                "weaknesses": [f"Verification provider failed: {type(exc).__name__}: {exc}"],
                "required_refinements": ["Retry quality assessment when verification provider is reachable."],
                "rationale": f"Structured LLM quality review failed: {exc}",
                "confidence": 0.0,
                "metadata": {"skill_slug": "quality-assessor", "track": track, "ansatz_family": normalize_family(ansatz_family)},
            }

    # Offline / deterministic heuristic mode (passes clean preflight candidates with conservative score).
    has_quantifiers = bool(re.search(r"(=|<=|>=|<|>|\\le|\\ge|forall|exists|对所有|存在|证明|构造)", problem, re.I))
    impact = 0.72 if track == "main_breakthrough" else 0.65
    feasibility = 0.65 if has_quantifiers else 0.45
    novelty = 0.65 if ansatz_family and not stagnation.family_attempts.get(normalize_family(ansatz_family)) else 0.50
    richness = 0.60
    scores = {"impact": impact, "feasibility": feasibility, "novelty": novelty, "richness": richness}
    scores["overall"] = _weighted_overall(scores)
    passed = scores["overall"] >= QUALITY_PASS_THRESHOLD and has_quantifiers
    return {
        "tool": "assess_problem_quality",
        "passed": passed,
        "review_status": "passed" if passed else "needs_refinement",
        "preflight_vetoes": [],
        "quality_scores": scores,
        "strengths": ["Passed deterministic anti-spin/anti-spec-hacking preflight checks."],
        "weaknesses": [] if has_quantifiers else ["Problem statement lacks explicit mathematical quantifiers or target inequality."],
        "required_refinements": [] if passed else ["Add explicit quantifiers, target inequality/structure, and falsification criteria."],
        "rationale": "Offline deterministic quality gate (configure live `verification` provider for deep LLM scoring).",
        "confidence": 0.55,
        "metadata": {"skill_slug": "quality-assessor", "track": track, "ansatz_family": normalize_family(ansatz_family), "mode": "offline"},
    }


def can_enter_problem_solving(project_state: Mapping[str, Any]) -> tuple[bool, str]:
    active_problem = str(project_state.get("active_problem") or "").strip()
    if not active_problem:
        return False, "No active problem selected yet."
    review = dict(project_state.get("problem_review") or {})
    if not review.get("passed") or review.get("review_status") != "passed":
        return False, "Active problem has not passed `assess_problem_quality` yet."
    meta = dict(review.get("metadata") or {})
    if meta.get("skill_slug") != "quality-assessor":
        return False, "Active problem review was not produced by the dedicated `quality-assessor` gate."
    overall = float((review.get("quality_scores") or {}).get("overall", 0.0) or 0.0)
    if overall < QUALITY_PASS_THRESHOLD:
        return False, f"Quality score {overall:.2f} is below solving threshold {QUALITY_PASS_THRESHOLD:.2f}."
    return True, "Quality gate passed; ready for Stage-2 problem solving."


class VerificationFunnel:
    """Cost-ordered 4-tier verifier: L0 fast probes -> L1 quality/novelty -> L2 pessimistic LLM -> L3 Lean 4."""

    def __init__(
        self,
        *,
        log_store: ResearchLogStore,
        stagnation: MathematicalStagnationMonitor,
        router: Any = None,
        dimension_review_count: int = 1,
        formal_dir: str | Path | None = None,
    ) -> None:
        self.log_store = log_store
        self.stagnation = stagnation
        self.router = router
        self.dimension_review_count = max(1, min(5, int(dimension_review_count)))
        self.formal_dir = Path(formal_dir).resolve() if formal_dir else None

    # ---- Level 0: Fast 0-LLM-token falsification probes ----
    def run_l0_probe(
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
        vetoes = run_preflight_veto(
            problem=claim or "unspecified probe",
            stagnation=self.stagnation,
            ansatz_family=ansatz_family,
            expected_upper_exponent=expected_upper_exponent,
            expected_lower_exponent=expected_lower_exponent,
            track=track,
        ) if claim else []

        concrete = probe_small_coloring_claim(
            colors=colors,
            cyclic=cyclic,
            prime_field_p=prime_field_p,
            poly_coeffs=poly_coeffs,
        )
        passed = (not vetoes) and bool(concrete.get("passed", True))
        if not passed and claim:
            self.log_store.append_verification_digest(
                claim=claim,
                proof=json.dumps(concrete, ensure_ascii=False)[:800],
                tier="l0_probe",
                scope="intermediate",
                passed=False,
                summary=f"L0 short-circuit rejection: vetoes={vetoes}; probe={concrete.get('probe')}",
            )
        return {
            "tier": "l0_probe",
            "passed": passed,
            "vetoes": vetoes,
            "concrete_probe": concrete,
        }

    # ---- Level 2: 3-Dimension Pessimistic LLM Verification with claim-hash cache ----
    def verify_dimension(
        self,
        *,
        dimension: str,
        claim: str,
        proof: str,
        context: str = "",
        scope: str = "intermediate",
        review_count: int | None = None,
    ) -> dict[str, Any]:
        dim = str(dimension).strip().lower()
        tier_key = f"l2_{dim}"
        cached = self.log_store.find_cached_verification(claim=claim, proof=proof, tier=tier_key, scope=scope)
        if cached is not None:
            return {
                "dimension": dim,
                "passed": True,
                "verdict": "correct",
                "cached": True,
                "claim_hash": cached["claim_hash"],
                "errors": [],
                "gaps": [],
                "hidden_assumptions": [],
                "repair_hints": [],
                "summary": f"Cache hit from memory/verification.jsonl ({cached['created_at']}): {cached['summary']}",
            }

        if self.router is None or not self.router.is_slot_live("verification"):
            return {
                "dimension": dim,
                "passed": False,
                "verdict": "inconclusive",
                "cached": False,
                "claim_hash": stable_claim_hash(claim),
                "errors": ["Verification model slot is offline; pessimistic rule treats unverified claims as not passed."],
                "gaps": [],
                "hidden_assumptions": [],
                "repair_hints": ["Configure a live `verification` or `main` provider to run L2 pessimistic verification."],
                "summary": "Offline verification slot: inconclusive (not passed).",
            }

        focus_map = {
            "assumption": (
                "Audit EVERY hypothesis, domain restriction, quantifier order, parameter threshold, and implicit regularity assumption. "
                "Flag any hidden assumption, unstated edge case, or misapplied cited theorem."
            ),
            "computation": (
                "Re-verify EVERY algebraic manipulation, exponent tradeoff, asymptotic O/o/Theta step, inequality sign, constant, and summation bound. "
                "Check whether the stated leading exponent actually follows from the inequalities."
            ),
            "logic": (
                "Audit end-to-end logical completeness: circular reasoning, unproved leaps, case omissions, missing reverse reductions, "
                "or conflating a restricted-family obstruction with a general lower bound."
            ),
        }
        focus = focus_map.get(dim, focus_map["logic"])
        count = max(1, min(5, int(review_count or self.dimension_review_count)))
        reviews: list[dict[str, Any]] = []
        for idx in range(count):
            user_prompt = (
                f"Reviewer #{idx + 1} — Adversarial Pessimistic Verification ({dim.upper()}).\n"
                f"Focus: {focus}\n"
                f"Scope: {scope}\n"
                "Pessimistic Rule: If ANY serious gap, hidden assumption, calculation slip, or uncertainty exists, return `incorrect` or `inconclusive` (NEVER `correct`).\n\n"
                f"Standalone Claim:\n{claim[:12000]}\n\n"
                f"Proof / Argument:\n{proof[:24000]}\n\n"
                f"Relevant Context:\n{context[:6000]}\n"
            )
            try:
                resp = self.router.generate_structured(
                    slot="verification",
                    system_prompt=f"You are an adversarial mathematical referee specializing in {dim} verification. Return strict JSON.",
                    messages=[{"role": "user", "content": user_prompt}],
                    schema=DIMENSION_REVIEW_SCHEMA,
                    schema_name=f"verify_{dim}",
                )
                reviews.append(dict(resp))
            except Exception as exc:
                reviews.append({
                    "verdict": "inconclusive",
                    "errors": [f"Reviewer call failed: {type(exc).__name__}: {exc}"],
                    "gaps": [],
                    "hidden_assumptions": [],
                    "repair_hints": ["Retry verification call."],
                    "summary": f"Verification call error: {exc}",
                })

        # Pessimistic aggregation: ANY reviewer non-correct or reporting errors/gaps/hidden assumptions FAILS.
        errors: list[str] = []
        gaps: list[str] = []
        hidden: list[str] = []
        hints: list[str] = []
        all_clean = bool(reviews)
        for rev in reviews:
            r_err = [str(x) for x in (rev.get("errors") or ()) if str(x).strip()]
            r_gap = [str(x) for x in (rev.get("gaps") or ()) if str(x).strip()]
            r_hid = [str(x) for x in (rev.get("hidden_assumptions") or ()) if str(x).strip()]
            r_hint = [str(x) for x in (rev.get("repair_hints") or ()) if str(x).strip()]
            errors.extend(r_err)
            gaps.extend(r_gap)
            hidden.extend(r_hid)
            hints.extend(r_hint)
            if str(rev.get("verdict") or "").lower() != "correct" or r_err or r_gap or r_hid:
                all_clean = False

        summary = (
            f"{dim} verification passed ({len(reviews)}/{len(reviews)} reviewers clean)."
            if all_clean
            else f"{dim} verification FAILED under pessimistic rule: {len(errors)} errors, {len(gaps)} gaps, {len(hidden)} hidden assumptions."
        )
        self.log_store.append_verification_digest(
            claim=claim,
            proof=proof,
            tier=tier_key,
            scope=scope,
            passed=all_clean,
            summary=summary,
            details={"errors": errors[:6], "gaps": gaps[:6], "hidden_assumptions": hidden[:6]},
        )
        return {
            "dimension": dim,
            "passed": all_clean,
            "verdict": "correct" if all_clean else "incorrect",
            "cached": False,
            "claim_hash": stable_claim_hash(claim),
            "errors": list(dict.fromkeys(errors))[:10],
            "gaps": list(dict.fromkeys(gaps))[:10],
            "hidden_assumptions": list(dict.fromkeys(hidden))[:10],
            "repair_hints": list(dict.fromkeys(hints))[:10],
            "summary": summary,
        }

    def verify_overall(
        self,
        *,
        claim: str,
        proof: str,
        context: str = "",
        scope: str = "intermediate",
        review_count: int | None = None,
    ) -> dict[str, Any]:
        """Run Assumption + Computation + Logic dimensions; pass ONLY if all three pass."""
        cached = self.log_store.find_cached_verification(claim=claim, proof=proof, tier="l2_pessimistic", scope=scope)
        if cached is not None:
            return {
                "tool": "verify_overall",
                "passed": True,
                "overall_verdict": "correct",
                "cached": True,
                "scope": scope,
                "claim_hash": cached["claim_hash"],
                "repair_targets": [],
                "summary": f"Overall L2 cache hit ({cached['created_at']}): {cached['summary']}",
            }

        assump = self.verify_dimension(dimension="assumption", claim=claim, proof=proof, context=context, scope=scope, review_count=review_count)
        comp = self.verify_dimension(dimension="computation", claim=claim, proof=proof, context=context, scope=scope, review_count=review_count)
        logic = self.verify_dimension(dimension="logic", claim=claim, proof=proof, context=context, scope=scope, review_count=review_count)

        passed = bool(assump["passed"]) and bool(comp["passed"]) and bool(logic["passed"])
        repair_targets = list(dict.fromkeys([
            *assump.get("errors", ()), *assump.get("hidden_assumptions", ()),
            *comp.get("errors", ()), *comp.get("gaps", ()),
            *logic.get("errors", ()), *logic.get("gaps", ()),
        ]))[:15]
        summary = (
            f"Overall L2 pessimistic verification PASSED ({scope}): assumption, computation, and logic all clean."
            if passed
            else f"Overall L2 pessimistic verification FAILED ({scope}): assumption={assump['passed']}, computation={comp['passed']}, logic={logic['passed']}."
        )
        self.log_store.append_verification_digest(
            claim=claim,
            proof=proof,
            tier="l2_pessimistic",
            scope=scope,
            passed=passed,
            summary=summary,
            details={"repair_targets": repair_targets[:8]},
        )
        self.log_store.append(
            record_type="verification",
            title=f"L2 verify_overall ({scope}): {'PASS' if passed else 'FAIL'}",
            summary=summary,
            content=json.dumps(
                {
                    "claim": claim[:1200],
                    "passed": passed,
                    "scope": scope,
                    "repair_targets": repair_targets,
                },
                indent=2,
                ensure_ascii=False,
            ),
            verification_tier="l2_pessimistic" if passed else "failed",
            tags=["verification", scope, "passed" if passed else "failed"],
        )
        return {
            "tool": "verify_overall",
            "passed": passed,
            "overall_verdict": "correct" if passed else "incorrect",
            "cached": False,
            "scope": scope,
            "claim_hash": stable_claim_hash(claim),
            "assumption_result": assump,
            "computation_result": comp,
            "logic_result": logic,
            "repair_targets": repair_targets,
            "summary": summary,
        }

    # ---- Level 3: Selective Lean 4 Formal Verification Gate ----
    def check_l3_lean_claim(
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
        wall_seconds: float = 60.0,
    ) -> dict[str, Any]:
        """Selective L3 Lean 4 kernel verification — refuses transitional polylog variants by default."""
        allowed_priorities = {"core_breakthrough", "reusable_infrastructure", "derived_conjecture"}
        if priority not in allowed_priorities:
            return {
                "tier": "l3_lean_verified",
                "admitted": False,
                "passed": False,
                "reason": (
                    f"L3 Lean formalization rejected priority={priority!r}. "
                    f"Reserve Lean budget for {sorted(allowed_priorities)}, not transitional polylog variants."
                ),
            }

        target_claim = claim_text or f"theorem {theorem_name} {statement}"
        if require_l2_gate and stable_claim_hash(target_claim) not in self.log_store.verified_claim_hashes():
            return {
                "tier": "l3_lean_verified",
                "admitted": False,
                "passed": False,
                "reason": (
                    "L3 admission gate blocked: run L0 probes and L2 `verify_overall` on this claim first "
                    "(or pass require_l2_gate=False explicitly for standalone infrastructure lemmas)."
                ),
            }

        from pathweaver.tasks.lean_proof.evaluator import LeanBackendUnavailableError, evaluate_lean_source

        instance: dict[str, Any] = {
            "schema_version": 1,
            "task_id": "lean_proof",
            "instance_id": f"autonomous-{theorem_name}",
            "data": {
                "theorem_name": theorem_name,
                "imports": list(imports),
                "preamble": preamble,
                "statement": statement,
                "allowed_axioms": ["Classical.choice", "Quot.sound", "propext"],
                "allow_sorry_seed": False,
            },
        }
        if self.formal_dir is not None and self.formal_dir.is_dir():
            instance["data"]["project_dir"] = str(self.formal_dir)

        try:
            ev = evaluate_lean_source(
                instance,
                proof_source,
                allow_sorry_search=False,
                wall_seconds=wall_seconds,
                use_warm_server=True,
                raise_on_unavailable=True,
            )
        except LeanBackendUnavailableError as exc:
            return {
                "tier": "l3_lean_verified",
                "admitted": True,
                "passed": False,
                "backend_available": False,
                "reason": str(exc),
            }

        formal_ok = bool(ev.feasible and ev.diagnostics.get("formal_verified"))
        summary = (
            f"L3 Lean 4 kernel VERIFIED `{theorem_name}` (axioms={ev.diagnostics.get('axioms', [])})."
            if formal_ok
            else f"L3 Lean 4 check failed for `{theorem_name}`: {list(ev.violations)[:3]}"
        )
        self.log_store.append_verification_digest(
            claim=target_claim,
            proof=proof_source,
            tier="l3_lean_verified",
            scope="intermediate",
            passed=formal_ok,
            summary=summary,
            details={
                "theorem_name": theorem_name,
                "axioms": ev.diagnostics.get("axioms", []),
                "violations": list(ev.violations)[:4],
            },
        )
        return {
            "tier": "l3_lean_verified",
            "admitted": True,
            "passed": formal_ok,
            "backend_available": True,
            "axioms": ev.diagnostics.get("axioms", []),
            "violations": list(ev.violations)[:6],
            "lean_messages": (ev.diagnostics.get("lean_messages") or [])[:6],
            "summary": summary,
        }
