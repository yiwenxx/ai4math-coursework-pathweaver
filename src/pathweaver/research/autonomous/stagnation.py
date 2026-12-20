"""Mathematical theory-level stagnation monitor and autopilot stability controller.

Unlike code-level AST monitors (`strategy_escape.py`), this tracks mathematical research progress:
ansatz families, leading asymptotic exponents, obstruction-farming streaks, repeated proof-repair
failures, and workflow-signature stalls. Distinguishes repairable `technical_failure` from
`structural_failure` (blacklisting dead ansatz families and triggering strategic pivots).
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

_HARD_BLOCKER_MARKERS: tuple[str, ...] = (
    "external permission",
    "missing api key",
    "missing credential",
    "requires user decision",
    "user approval",
    "budget exhausted",
    "hard blocker",
    "manual review required",
)


def classify_blocker(blocker: str) -> str:
    text = str(blocker or "").strip().lower()
    if not text:
        return "none"
    if any(marker in text for marker in _HARD_BLOCKER_MARKERS):
        return "hard"
    return "soft"


def normalize_family(name: str) -> str:
    clean = "_".join(str(name or "").strip().lower().replace("-", "_").split())
    return clean


@dataclass
class MathematicalStagnationMonitor:
    """Tracks mathematical frontier progress and enforces structural-failure pivots."""

    best_upper_exponent: float | None = None
    best_lower_exponent: float | None = None
    active_family: str = ""
    blocked_families: dict[str, str] = field(default_factory=dict)
    family_attempts: dict[str, int] = field(default_factory=dict)
    family_obstructions: dict[str, int] = field(default_factory=dict)
    family_no_progress: dict[str, int] = field(default_factory=dict)
    no_exponent_progress_streak: int = 0
    correction_attempts: int = 0
    stagnant_signature_count: int = 0
    last_signature: str = ""
    iteration_count: int = 0
    history: list[dict[str, Any]] = field(default_factory=list)

    # Thresholds tuned directly from PathWeaver JSP-000158 Wave-1/Wave-2 failure trajectories.
    max_obstructions_per_family: int = 2
    max_no_progress_per_family: int = 2
    max_correction_attempts: int = 3
    consolidation_interval: int = 6
    exponent_eps: float = 1e-6

    def blacklist_family(self, family: str, reason: str) -> None:
        key = normalize_family(family)
        if key:
            self.blocked_families[key] = str(reason or "structural failure").strip()[:300]

    def is_family_blocked(self, family: str) -> tuple[bool, str]:
        key = normalize_family(family)
        if not key:
            return False, ""
        reason = self.blocked_families.get(key)
        if reason is not None:
            return True, reason
        return False, ""

    def record_turn(
        self,
        *,
        ansatz_family: str = "",
        upper_exponent: float | None = None,
        lower_exponent: float | None = None,
        outcome_kind: str = "progress",
        verification_verdict: str = "",
        workflow_signature: str = "",
        is_derived_conjecture: bool = False,
        note: str = "",
    ) -> dict[str, Any]:
        """Record one research turn and classify any failure as technical vs structural."""
        self.iteration_count += 1
        fam = normalize_family(ansatz_family) or self.active_family or "unspecified"
        self.active_family = fam
        self.family_attempts[fam] = self.family_attempts.get(fam, 0) + 1

        exponent_improved = False
        if upper_exponent is not None:
            u = float(upper_exponent)
            if self.best_upper_exponent is None or u < self.best_upper_exponent - self.exponent_eps:
                self.best_upper_exponent = u
                exponent_improved = True
        if lower_exponent is not None:
            lo = float(lower_exponent)
            if self.best_lower_exponent is None or lo > self.best_lower_exponent + self.exponent_eps:
                self.best_lower_exponent = lo
                exponent_improved = True

        # Check workflow signature repetition (Moonshine autopilot stall detector).
        sig = str(workflow_signature or "").strip()
        if sig and sig == self.last_signature:
            self.stagnant_signature_count += 1
        elif sig:
            self.stagnant_signature_count = 0
            self.last_signature = sig

        # Track correction retries on failing verification.
        verdict = str(verification_verdict or "").strip().lower()
        if verdict in {"incorrect", "needs_correction", "failed"}:
            self.correction_attempts += 1
        elif verdict in {"verified", "passed", "correct"}:
            self.correction_attempts = 0

        kind = str(outcome_kind or "progress").strip().lower()
        if kind in {"obstruction", "restricted_obstruction", "failed_path"}:
            self.family_obstructions[fam] = self.family_obstructions.get(fam, 0) + 1

        meaningful_progress = exponent_improved or (
            is_derived_conjecture and verdict in {"verified", "passed", "correct"}
        )
        if meaningful_progress:
            self.no_exponent_progress_streak = 0
            self.family_no_progress[fam] = 0
        else:
            self.no_exponent_progress_streak += 1
            self.family_no_progress[fam] = self.family_no_progress.get(fam, 0) + 1

        # Classify failure mode & check structural-escape triggers.
        failure_class = "none"
        recommended_action = "continue"
        reason = ""

        if self.family_obstructions.get(fam, 0) >= self.max_obstructions_per_family and not meaningful_progress:
            failure_class = "structural_failure"
            reason = (
                f"Ansatz family `{fam}` produced {self.family_obstructions[fam]} obstructions without "
                "improving the leading exponent or yielding a verified breakthrough; blacklisting family."
            )
            self.blacklist_family(fam, reason)
            recommended_action = "cross_domain_explore"
        elif self.family_no_progress.get(fam, 0) >= self.max_no_progress_per_family and not is_derived_conjecture:
            failure_class = "structural_failure"
            reason = (
                f"Ansatz family `{fam}` ran {self.family_no_progress[fam]} turns with unchanged leading exponent "
                "(polylog-polishing / local-trap stall); blacklisting family and forcing pivot."
            )
            self.blacklist_family(fam, reason)
            recommended_action = "strengthening"
        elif self.correction_attempts >= self.max_correction_attempts:
            failure_class = "structural_failure"
            reason = (
                f"Verification failed across {self.correction_attempts} consecutive repair attempts; "
                "escalating from proof correction to strengthening / reformulation."
            )
            recommended_action = "strengthening"
        elif verdict in {"incorrect", "needs_correction", "failed"}:
            failure_class = "technical_failure"
            reason = "Local verification defect detected; apply targeted repair before expanding."
            recommended_action = "proof_corrector"

        event = {
            "iteration": self.iteration_count,
            "family": fam,
            "upper_exponent": upper_exponent,
            "lower_exponent": lower_exponent,
            "exponent_improved": exponent_improved,
            "outcome_kind": kind,
            "verification_verdict": verdict,
            "failure_class": failure_class,
            "recommended_action": recommended_action,
            "reason": reason,
            "note": str(note or "")[:240],
        }
        self.history.append(event)
        if len(self.history) > 64:
            self.history.pop(0)
        return event

    def needs_consolidation(
        self,
        *,
        open_questions_count: int = 0,
        failed_paths_count: int = 0,
        blocker: str = "",
    ) -> tuple[bool, str]:
        if self.stagnant_signature_count >= 2:
            return True, "workflow signature repeated across autonomous turns"
        if self.iteration_count > 0 and self.iteration_count % self.consolidation_interval == 0:
            return True, "periodic long-run state compression"
        if open_questions_count + failed_paths_count >= 8:
            return True, "many unresolved gaps or failed paths are accumulating"
        if classify_blocker(blocker) == "soft":
            return True, "soft blocker should be shrunk into a concrete local check"
        return False, ""

    def autopilot_policy(
        self,
        *,
        blocker: str = "",
        open_questions_count: int = 0,
        failed_paths_count: int = 0,
        final_verified: bool = False,
    ) -> dict[str, Any]:
        if final_verified:
            return {
                "action": "complete",
                "blocker_kind": "none",
                "reason": "final verification gate passed",
                "should_stop": True,
            }
        b_kind = classify_blocker(blocker)
        if b_kind == "hard":
            return {
                "action": "stop",
                "blocker_kind": b_kind,
                "reason": f"hard blocker requires user decision or external access: {blocker}",
                "should_stop": True,
            }
        # Structural pivot takes precedence over generic continuation.
        if self.history and self.history[-1].get("failure_class") == "structural_failure":
            return {
                "action": str(self.history[-1].get("recommended_action") or "strengthening"),
                "blocker_kind": b_kind,
                "reason": str(self.history[-1].get("reason") or "structural failure pivot"),
                "should_stop": False,
            }
        consolidate, reason = self.needs_consolidation(
            open_questions_count=open_questions_count,
            failed_paths_count=failed_paths_count,
            blocker=blocker,
        )
        if consolidate:
            return {
                "action": "consolidate",
                "blocker_kind": b_kind,
                "reason": reason,
                "should_stop": False,
            }
        return {
            "action": "continue",
            "blocker_kind": b_kind,
            "reason": "no stability intervention needed",
            "should_stop": False,
        }

    def format_prompt_block(self) -> str:
        lines = [
            "Mathematical Frontier & Stagnation State:",
            f"- Best leading upper exponent: {self.best_upper_exponent if self.best_upper_exponent is not None else '(unset)'}",
            f"- Best leading lower exponent: {self.best_lower_exponent if self.best_lower_exponent is not None else '(unset)'}",
            f"- Active ansatz family: {self.active_family or '(none)'}",
            f"- No-exponent-progress streak: {self.no_exponent_progress_streak}",
            f"- Consecutive repair attempts: {self.correction_attempts}/{self.max_correction_attempts}",
        ]
        if self.blocked_families:
            lines.append("- STRUCTURALLY BLOCKED FAMILIES (DO NOT REVISIT OR FARM MICRO-VARIANTS):")
            for fam, reason in sorted(self.blocked_families.items()):
                lines.append(f"  * `{fam}`: {reason}")
        return "\n".join(lines)

    def to_dict(self) -> dict[str, Any]:
        return {
            "best_upper_exponent": self.best_upper_exponent,
            "best_lower_exponent": self.best_lower_exponent,
            "active_family": self.active_family,
            "blocked_families": dict(self.blocked_families),
            "family_attempts": dict(self.family_attempts),
            "family_obstructions": dict(self.family_obstructions),
            "family_no_progress": dict(self.family_no_progress),
            "no_exponent_progress_streak": self.no_exponent_progress_streak,
            "correction_attempts": self.correction_attempts,
            "stagnant_signature_count": self.stagnant_signature_count,
            "last_signature": self.last_signature,
            "iteration_count": self.iteration_count,
            "history": list(self.history[-32:]),
        }

    @classmethod
    def from_dict(cls, raw: Mapping[str, Any] | None) -> "MathematicalStagnationMonitor":
        if not isinstance(raw, Mapping):
            return cls()
        return cls(
            best_upper_exponent=float(raw["best_upper_exponent"]) if raw.get("best_upper_exponent") is not None else None,
            best_lower_exponent=float(raw["best_lower_exponent"]) if raw.get("best_lower_exponent") is not None else None,
            active_family=str(raw.get("active_family", "")),
            blocked_families={str(k): str(v) for k, v in dict(raw.get("blocked_families") or {}).items()},
            family_attempts={str(k): int(v) for k, v in dict(raw.get("family_attempts") or {}).items()},
            family_obstructions={str(k): int(v) for k, v in dict(raw.get("family_obstructions") or {}).items()},
            family_no_progress={str(k): int(v) for k, v in dict(raw.get("family_no_progress") or {}).items()},
            no_exponent_progress_streak=int(raw.get("no_exponent_progress_streak", 0)),
            correction_attempts=int(raw.get("correction_attempts", 0)),
            stagnant_signature_count=int(raw.get("stagnant_signature_count", 0)),
            last_signature=str(raw.get("last_signature", "")),
            iteration_count=int(raw.get("iteration_count", 0)),
            history=[dict(x) for x in (raw.get("history") or ()) if isinstance(x, Mapping)][-32:],
        )
