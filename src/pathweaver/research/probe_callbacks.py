"""Fast zero-LLM-token L0 counterexample & sanity probes for PathWeaver claims and conjectures.

Wires real domain falsifiers into `blueprint.probe_and_dispatch_conjectures(..., probe_callbacks=...)`
and into the autonomous research verification funnel (L0 tier).
"""
from __future__ import annotations

from collections.abc import Callable, Sequence
import json
import re
from typing import Any

from pathweaver.research.claims import Claim


def _extract_json_array(text: str) -> list[int] | None:
    for match in re.finditer(r"\[(?:\s*\d+\s*,){3,}\s*\d+\s*\]", text):
        try:
            arr = json.loads(match.group(0))
        except json.JSONDecodeError:
            continue
        if isinstance(arr, list) and len(arr) >= 4 and all(type(x) is int for x in arr):
            return arr
    return None


def probe_jsp158_inline_coloring(claim: Claim) -> dict[str, Any] | None:
    """If a claim asserts a concrete integer coloring or cyclic ABBA-free table, verify it exhaustively."""
    text = f"{claim.statement}\n{claim.scope}"
    colors = _extract_json_array(text)
    if colors is None:
        return None
    low = text.lower()
    if "cyclic" in low or "abba" in low or "mod" in low:
        from pathweaver.tasks.jsp158_coloring.cyclic import verify_template

        res = verify_template({"colors": colors}, three_colors=False)
        if not res.get("valid"):
            return {
                "summary": f"L0 cyclic ABBA counterexample found for {claim.id}: {res.get('violation_count')} violations",
                "evidence_file": f"probes/{claim.id}-cyclic-counterexample.json",
                "content": json.dumps(res, indent=2, ensure_ascii=False),
            }
        return None

    from pathweaver.tasks.jsp158_coloring.evaluator import evaluate

    n = len(colors)
    inst = {"schema_version": 1, "task_id": "jsp158_coloring", "instance_id": f"probe-{claim.id}", "data": {"n": n}}
    sol = {"schema_version": 1, "task_id": "jsp158_coloring", "instance_id": inst["instance_id"], "solution": {"colors": colors}}
    ev = evaluate(inst, sol)
    if not ev.feasible:
        return {
            "summary": f"L0 4-AP counterexample refuted {claim.id} on N={n}: {ev.violations[:2]}",
            "evidence_file": f"probes/{claim.id}-4ap-counterexample.json",
            "content": json.dumps(
                {
                    "claim_id": claim.id,
                    "n": n,
                    "violations": list(ev.violations),
                    "diagnostics": ev.diagnostics,
                },
                indent=2,
                ensure_ascii=False,
            ),
        }
    return None


def probe_jsp158_finite_field_shear(claim: Claim) -> dict[str, Any] | None:
    """Fast finite-field F_{p^2} probe against false universal rational-shear / trace-denominator conjectures."""
    text = f"{claim.statement} {claim.scope}".lower()
    if not any(k in text for k in ("trace", "denominator", "rational shear", "f_25", "f_{25}", "f_{p^2}", "abba-free")):
        return None
    if any(k in text for k in ("obstruct", "impossible", "exists an abba", "always has abba", "at most", "d <= 2", "d<=2")):
        return None
    if not any(k in text for k in ("abba-free", "avoids abba", "no abba", "without abba", "for all prime")):
        return None

    from pathweaver.tasks.jsp158_coloring.ff_probe import QuadraticField, probe_rational_shear

    def _trace_den(f: QuadraticField, z: int) -> int:
        gamma = f.elem(0, 1)
        u, _ = f.coords(z)
        tr = f.elem((2 * u) % f.p, 0)
        return f.add[gamma][tr]

    witness = probe_rational_shear(5, [0, 0, 0, 1], _trace_den)
    if witness.get("has_zero_third_difference"):
        return {
            "summary": f"L0 F_25 rational-shear probe found ABBA witness refuting universal claim {claim.id}",
            "evidence_file": f"probes/{claim.id}-ff25-counterexample.json",
            "content": json.dumps(witness, indent=2, ensure_ascii=False),
        }
    return None


def probe_jsp158_tautological_formula(claim: Claim) -> dict[str, Any] | None:
    """Flag tautological exponential-sum re-encodings of h(N) as non-asymptotic (spec-hacking guard)."""
    text = f"{claim.statement} {claim.scope} {claim.gap}".lower()
    has_exp_sum = any(k in text for k in ("2^{n", "2^(n", "all graphs", "2^binom", "2^{\\binom", "sum over all graphs", "所有图"))
    claims_explicit_order = any(k in text for k in ("explicit growth", "asymptotic order", "theta(", "显式增长阶", "闭合增长阶"))
    if has_exp_sum and claims_explicit_order:
        return {
            "summary": f"L0 spec-hacking guard: {claim.id} claims explicit growth order via exponential graph-sum encoding.",
            "evidence_file": f"probes/{claim.id}-spec-guard.json",
            "content": json.dumps(
                {
                    "claim_id": claim.id,
                    "reason": "Exponential graph-sum high-order moment ratio re-encodes min_G X(G)=h(N) without determining asymptotic growth.",
                },
                indent=2,
                ensure_ascii=False,
            ),
        }
    return None


def probe_small_coloring_claim(
    *,
    colors: Sequence[int] | None = None,
    cyclic: bool = False,
    prime_field_p: int | None = None,
    poly_coeffs: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Direct L0 probe helper callable from autonomous tools or CLI."""
    if colors is not None:
        arr = [int(c) for c in colors]
        if cyclic:
            from pathweaver.tasks.jsp158_coloring.cyclic import verify_template

            res = verify_template({"colors": arr}, three_colors=False)
            return {"probe": "jsp158_cyclic_abba", "passed": bool(res.get("valid")), "result": res}
        from pathweaver.tasks.jsp158_coloring.evaluator import evaluate

        inst = {"schema_version": 1, "task_id": "jsp158_coloring", "instance_id": "l0-probe", "data": {"n": len(arr)}}
        sol = {"schema_version": 1, "task_id": "jsp158_coloring", "instance_id": "l0-probe", "solution": {"colors": arr}}
        ev = evaluate(inst, sol)
        return {
            "probe": "jsp158_4ap_interval",
            "passed": bool(ev.feasible),
            "objectives": list(ev.objectives) if ev.objectives else None,
            "violations": list(ev.violations)[:5],
            "diagnostics": ev.diagnostics,
        }

    if prime_field_p is not None:
        from pathweaver.tasks.jsp158_coloring.ff_probe import QuadraticField, probe_third_difference_zero

        p = int(prime_field_p)
        coeffs = [int(c) for c in (poly_coeffs or (0, 0, 0, 1))]
        field = QuadraticField.build(p)
        res = probe_third_difference_zero(field, lambda f, z: f.eval_poly(coeffs, z))
        return {
            "probe": f"ff_p{p}_third_diff",
            "passed": not bool(res.get("has_zero_third_difference")),
            "result": res,
        }

    return {"probe": "noop", "passed": True, "detail": "No concrete witness inputs provided."}


def default_probe_callbacks(task_id: str = "") -> tuple[Callable[[Claim], dict[str, Any] | None], ...]:
    """Return fast, zero-LLM-token left-prong falsification callbacks for `probe_and_dispatch_conjectures`."""
    tid = str(task_id or "").strip().lower()
    if tid in {"", "jsp158", "jsp158_coloring"}:
        return (
            probe_jsp158_inline_coloring,
            probe_jsp158_finite_field_shear,
            probe_jsp158_tautological_formula,
        )
    return (probe_jsp158_tautological_formula,)
