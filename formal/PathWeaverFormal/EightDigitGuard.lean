namespace PathWeaverFormal.EightDigitGuard

/-- The dyadic phase of an endpoint distance. At positive distance, depth
    n represents floor(log₂(2e/p)) = -1-n using integer inequalities.
    Distance zero has phase zero. -/
def DistancePhase (p e r : Nat) : Prop :=
  (e = 0 ∧ r = 0) ∨
  ∃ n : Nat, 2 ^ (n + 1) * e < p ∧ p ≤ 2 ^ (n + 2) * e ∧ r = 2 - n % 3

/-- Within one half, testing equality of digit parities is equivalent to
    testing equality of endpoint-distance parities. Phase two retains them. -/
def MatchingDistances (p a b : Nat) : Prop :=
  ∃ r : Nat, DistancePhase p a r ∧ DistancePhase p b r ∧
    (r = 2 → a % 2 = b % 2)

private theorem phaseAtQuarter {p e r : Nat} (positive : 0 < p)
    (quarter : p ≤ 4 * e) (phase : DistancePhase p e r) : r = 2 := by
  rcases phase with ⟨zero, _⟩ | ⟨n, lower, _, residue⟩
  · omega
  · cases n with
    | zero => simpa using residue
    | succ n =>
      have powers : (2 : Nat) ^ 2 ≤ 2 ^ (n.succ + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have bound : 4 * e ≤ 2 ^ (n.succ + 1) * e := Nat.mul_le_mul_right e powers
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans quarter bound) lower)

/-- The only distances below a quarter with phase two are below a sixteenth. -/
theorem smallDistanceInGatedPhase {p e : Nat}
    (small : 4 * e < p) (phase : DistancePhase p e 2) : 16 * e < p := by
  rcases phase with ⟨_, impossible⟩ | ⟨n, lower, upper, residue⟩
  · omega
  · by_cases first : n = 0
    · subst n
      change p ≤ 4 * e at upper
      omega
    · have deep : 3 ≤ n := by omega
      have powers : (2 : Nat) ^ 4 ≤ 2 ^ (n + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e powers) lower

/-- The two half orders with exactly one carry have inner distances v,v+s
    and outer distances u,w. Both pairs contain a distance at least p/4
    whenever the inner phases agree. -/
theorem mirroredPairsReachQuarter {p s v u w r : Nat}
    (nearOuter : u + v = s) (farOuter : w + 2 * s + v = p)
    (innerHalf : 2 * (v + s) < p) (outerHalf : p ≤ 2 * (v + 2 * s))
    (innerNear : DistancePhase p v r) (innerFar : DistancePhase p (v + s) r) :
    p ≤ 4 * (v + s) ∧ (p ≤ 4 * u ∨ p ≤ 4 * w) := by
  have innerQuarter : p ≤ 4 * (v + s) := by omega
  refine ⟨innerQuarter, ?_⟩
  have gated : r = 2 := phaseAtQuarter (by omega) innerQuarter innerFar
  subst r
  have tiny : 16 * v < p := smallDistanceInGatedPhase (by omega) innerNear
  omega

/-- For odd p the once-wrapped ABBA geometry is incompatible with both
    within-half pairs having equal eight-digit labels. -/
theorem noOneCarryABBA {p s v u w : Nat} (odd : p % 2 = 1)
    (nearOuter : u + v = s) (farOuter : w + 2 * s + v = p)
    (innerHalf : 2 * (v + s) < p) (outerHalf : p ≤ 2 * (v + 2 * s))
    (inner : MatchingDistances p v (v + s)) (outer : MatchingDistances p u w) :
    False := by
  obtain ⟨ri, nearPhase, farPhase, innerParity⟩ := inner
  obtain ⟨ro, leftPhase, rightPhase, outerParity⟩ := outer
  obtain ⟨innerQuarter, outerQuarter⟩ :=
    mirroredPairsReachQuarter nearOuter farOuter innerHalf outerHalf nearPhase farPhase
  have positive : 0 < p := by omega
  have sameInner := innerParity (phaseAtQuarter positive innerQuarter farPhase)
  have outerGated : ro = 2 := by
    rcases outerQuarter with left | right
    · exact phaseAtQuarter positive left leftPhase
    · exact phaseAtQuarter positive right rightPhase
  have sameOuter := outerParity outerGated
  omega

#print axioms smallDistanceInGatedPhase
#print axioms mirroredPairsReachQuarter
#print axioms noOneCarryABBA

end PathWeaverFormal.EightDigitGuard
