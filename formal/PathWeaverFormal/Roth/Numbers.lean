import PathWeaverFormal.Roth.Bisection

/-! Order and power rules for the estimates, with explicit signs. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

theorem pow_mul {K : Type} [Semiring K] (x : K) (m n : Nat) :
    x^(m*n)=(x^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_succ]

theorem one_pow {K : Type} [Semiring K] (n : Nat) : (1:K)^n=1 := by
  induction n with
  | zero => rw [Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ,ih,Semiring.mul_one]

namespace R
variable {x y z u a b c d : Real} {m n : Nat}

theorem sq (x : Real) : 0≤x*x := by
  have := OrderedRing.sq_nonneg (a := x)
  grind only

theorem mul0 (px : 0≤x) (py : 0≤y) : 0≤x*y := OrderedRing.mul_nonneg px py
theorem mulP (px : 0<x) (py : 0<y) : 0<x*y := OrderedRing.mul_pos px py
theorem mulL (h : x≤y) (p : 0≤z) : z*x≤z*y := OrderedRing.mul_le_mul_of_nonneg_left h p
theorem mulR (h : x≤y) (p : 0≤z) : x*z≤y*z := OrderedRing.mul_le_mul_of_nonneg_right h p
theorem strictL (h : x<y) (p : 0<z) : z*x<z*y := OrderedRing.mul_lt_mul_of_pos_left h p
theorem strictR (h : x<y) (p : 0<z) : x*z<y*z := OrderedRing.mul_lt_mul_of_pos_right h p

theorem mono (l : a≤b) (r : c≤d) (pa : 0≤a) (pd : 0≤d) : a*c≤b*d :=
  le_trans (mulL r pa) (mulR l pd)

theorem cancelL (p : 0<z) (h : z*x≤z*y) : x≤y := by
  by_cases l : y<x
  · have := strictL l p;grind only
  · grind only
theorem cancelR (p : 0<z) (h : x*z≤y*z) : x≤y := by
  by_cases l : y<x
  · have := strictR l p;grind only
  · grind only
theorem ltL (p : 0≤z) (h : z*x<z*y) : x<y := by
  by_cases l : y≤x
  · have := mulL l p;grind only
  · grind only
theorem ltR (p : 0≤z) (h : x*z<y*z) : x<y := by
  by_cases l : y≤x
  · have := mulR l p;grind only
  · grind only

theorem le_sq (py : 0≤y) (h : x*x≤y*y) : x≤y := by
  by_cases lo : y<x
  · have a := strictR lo (by grind only : 0<x)
    have b := mulL (le_of_lt lo) py
    grind only
  · grind only

theorem of_sq (px : 0≤x) (py : 0≤y) (e : x*x=y*y) : x=y :=
  le_antisymm (le_sq py (le_of_eq e)) (le_sq px (le_of_eq e.symm))

theorem pow0 (px : 0≤x) (n : Nat) : 0≤x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero];grind only
  | succ n ih => rw [Semiring.pow_succ];exact mul0 ih px

theorem powP (px : 0<x) (n : Nat) : 0<x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero];grind only
  | succ n ih => rw [Semiring.pow_succ];exact mulP ih px

theorem pow_le (px : 0≤x) (le : x≤y) (n : Nat) : x^n≤y^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero];exact le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact mono ih le (pow0 px n) (le_trans px le)

theorem pow_lt (px : 0≤x) (le : x<y) (hn : 0<n) : x^n<y^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact lt_of_le_of_lt (mulR (pow_le px (le_of_lt le) n) px)
      (strictL le (powP (lt_of_le_of_lt px le) _))

theorem of_pow (py : 0≤y) (hn : 0<n) (h : x^n≤y^n) : x≤y := by
  by_cases p : y<x
  · have := pow_lt py p hn;grind only
  · grind only

theorem one_le_pow (p : 1≤x) (n : Nat) : 1≤x^n := by
  have := pow_le (by grind only) p n
  rw [one_pow] at this
  exact this

theorem pow_mono (p : 1≤x) (h : m≤n) : x^m≤x^n := by
  obtain ⟨s,rfl⟩ := Nat.le.dest h
  rw [Semiring.pow_add]
  have := mulL (one_le_pow p s) (pow0 (by grind only : 0≤x) m)
  rw [Semiring.mul_one] at this;exact this

theorem invP (p : 0<x) : 0<x⁻¹ := by
  apply ltL (le_of_lt p)
  rw [Semiring.mul_zero,Field.mul_inv_cancel (by grind only)]
  grind only

theorem divP (p : 0<x) (q : 0<y) : 0<x/y := by
  rw [Field.div_eq_mul_inv];exact mulP p (invP q)

theorem div0 (p : 0≤x) (q : 0<y) : 0≤x/y := by
  rw [Field.div_eq_mul_inv];exact mul0 p (le_of_lt (invP q))

theorem div_le (p : 0<z) : x/z≤y ↔ x≤y*z := by
  constructor
  · intro h
    have := mulR h (le_of_lt p)
    rw [Field.div_mul_cancel (by grind only)] at this
    exact this
  · intro h
    apply cancelR p
    rw [Field.div_mul_cancel (by grind only)]
    exact h

theorem le_div (p : 0<z) : x≤y/z ↔ x*z≤y := by
  constructor
  · intro h
    have := mulR h (le_of_lt p)
    rw [Field.div_mul_cancel (by grind only)] at this
    exact this
  · intro h
    apply cancelR p
    rw [Field.div_mul_cancel (by grind only)]
    exact h

theorem nat_le : (↑m:Real)≤↑n ↔ m≤n :=
  ⟨OrderedRing.le_of_natCast_le_natCast _ _, OrderedRing.natCast_le_natCast_of_le _ _⟩

theorem nat_lt : (↑m:Real)<↑n ↔ m<n := by
  rw [Std.LawfulOrderLT.lt_iff,nat_le,nat_le];omega

theorem nat0 (n : Nat) : (0:Real)≤↑n := by
  have := nat_le.mpr (Nat.zero_le n)
  rw [Semiring.natCast_zero] at this;exact this

theorem natP (p : 0<n) : (0:Real)<↑n := by
  have := nat_lt.mpr p
  rw [Semiring.natCast_zero] at this;exact this

theorem cast_pow (m n : Nat) : (↑(m^n):Real)=(m:Real)^n := by
  induction n with
  | zero => rw [Nat.pow_zero,Semiring.natCast_one,Semiring.pow_zero]
  | succ n ih => rw [Nat.pow_succ,Semiring.natCast_mul,ih,Semiring.pow_succ]

end R
end
end PathWeaverFormal.Roth
