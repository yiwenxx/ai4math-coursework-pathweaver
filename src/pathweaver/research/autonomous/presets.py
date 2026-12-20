"""Domain research presets seeded from PathWeaver's real exploration trajectories."""
from __future__ import annotations

from typing import Any

JSP158_PROBLEM_MD = """# Erdős #160 (JSP-000158): Growth Rate & Coupled-Color Structure

## Target Problem
Let $h(N)$ be the minimum number of colors needed to color $\\{0, \\dots, N-1\\}$ so that every
non-trivial 4-term arithmetic progression (4-AP) uses at least 3 distinct colors.

## Verified Frontier Baseline (as of 2026-12-20)
- **Best verified lower exponent** in $\\log h(N)$ vs $\\log N$: **`1/4`**
  ($\\log h(N) \\ge c (\\log N / \\log\\log N)^{1/4}$, via single-color-class 3-AP-free Roth/Kelley–Meka).
- **Best verified upper exponent** in $\\log h(N)$ vs $\\log N$: **`2/3`**
  ($\\log h(N) \\ll (\\log N)^{2/3} (\\log\\log N)^{5/3}$ paper / $(\\log\\log N)^3 (\\log\\log\\log N)^{2/3}$ Lean).

## Structurally Blocked Families (DO NOT REVISIT)
1. `finite_field_norm_frobenius`: Wave-1 exhausted ~250 calls proving micro-variants of $\\mathbb{F}_{q^3}$ cubic-norm / Frobenius obstructions without improving below $1/4$ or $5/21$.
2. `thin_shell_2_3_polishing`: Outer cost $T/\\sqrt{D}$ vs inner cost $D$ balances structurally at $D = T^{2/3}$; tuning sum sizes or check counts only shifts iterated logs.
3. `single_class_roth_3ap_only`: Using $M \\le h(N) r_3(M)$ cannot beat $1/4$ without improving Kelley–Meka for 3-AP-free sets, and `LARGE-MOMENT-EXAMPLE` shows fixed-window moments alone fail to force $o(L^2)$ generators.
4. `spec_hacking_exponential_sum`: High-order moment ratios over $2^{\\binom{N}{2}}$ graphs (e.g. $R_N$) re-encode $\\min_G X(G) = h(N)$ without giving asymptotic order.

## High-Leverage Active Research Tracks
- **Track A (Lower-bound breakthrough — `all_class_companion_energy`)**: Couple ALL $r$ color classes simultaneously via the companion-pair weighted graph $H_0$ (`CompanionEnergy.lean`: $\\sum_j u_j^T H u_j = 3r^2 m - 3rP$, $-\\lambda_{\\min}(H_0) \\ge 3(P-m)/(N(r-1))$). First probe small $N$ and $\\mathbb{Z}_p$ in Python to measure empirical scaling of $-\\lambda_{\\min}(H_0)$ and test whether a coloring-independent spectral upper bound or multi-class coupling strictly separates $h(N)$ from single-class $r_3(N)$ bounds.
- **Track B (Upper-bound breakthrough — `cross_domain_sub_2_3`)**: Use `cross-domain-explore` + `literature-survey` to find a separator/encoding mechanism that breaks the $T/\\sqrt{D}$ vs $D$ tradeoff. Pass a 1-page dimensional check proving leading exponent $< 2/3$ BEFORE writing long proofs or Lean modules.
- **Track C (Publishable derived conjectures — `derived_conjecture`)**: Distill standalone novel theorems/conjectures (e.g., sharp classification of non-polynomial shear rigidity, exact spectral energy threshold for coupled 4-AP colorings) and verify novelty against arXiv before formalizing.
"""


def get_preset(name: str) -> dict[str, Any]:
    key = str(name or "").strip().lower()
    if key in {"jsp158", "erdos160", "erdos-160"}:
        return {
            "preset": "jsp158",
            "problem_markdown": JSP158_PROBLEM_MD,
            "best_upper_exponent": 2.0 / 3.0,
            "best_lower_exponent": 0.25,
            "blocked_families": {
                "finite_field_norm_frobenius": "Wave-1 exhausted ~250 calls inside F_{q^3} cubic-norm/Frobenius perturbations with 0 breakthroughs below 1/4.",
                "thin_shell_2_3_polishing": "Tradeoff T/sqrt(D) vs D structurally locks leading exponent at 2/3; further check/sampling tweaks only change polylog factors.",
                "single_class_roth_3ap_only": "Single-color-class 3-AP-free reduction M <= h(N) r_3(M) cannot surpass 1/4 without improving Kelley-Meka; pure fixed-window moments also hit LARGE-MOMENT-EXAMPLE.",
                "restricted_model_without_reduction": "Selector/parity-fiber lower bounds without cost-preserving reverse reductions do not bound general h(N).",
                "spec_hacking_exponential_sum": "Exponential graph-sum high-order moment ratio R_N re-encodes min_G X(G)=h(N) without determining asymptotic growth.",
            },
            "initial_failed_paths": [
                {
                    "title": "Blocked: F_{q^3} cubic-norm / Frobenius perturbation family",
                    "ansatz_family": "finite_field_norm_frobenius",
                    "summary": "250+ Wave-1 calls farmed restricted obstructions inside this family without breaking alpha < 1/4. Blacklisted.",
                },
                {
                    "title": "Blocked: Single-layer thin-shell 2/3 polylog polishing",
                    "ansatz_family": "thin_shell_2_3_polishing",
                    "summary": "8 consecutive Wave-2 manuscripts remained locked at (log N)^(2/3) due to T/sqrt(D) vs D balance. Blacklisted unless tradeoff changes.",
                },
                {
                    "title": "Blocked: Single-color-class 3-AP-free lower-bound route",
                    "ansatz_family": "single_class_roth_3ap_only",
                    "summary": "7 consecutive Wave-2 Roth manuscripts remained locked at (log N)^(1/4); must couple multiple color classes (e.g. CompanionEnergy).",
                },
            ],
            "initial_focus": (
                "Stage-1 Design: choose between Track A (`all_class_companion_energy`: probe small-N/Z_p spectral bounds in Python first), "
                "Track B (`cross_domain_sub_2_3`: dimensional check for exponent < 2/3), or Track C (`derived_conjecture`), then pass `assess_problem_quality`."
            ),
        }
    return {}
