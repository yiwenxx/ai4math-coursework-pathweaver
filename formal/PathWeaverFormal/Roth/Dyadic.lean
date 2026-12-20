import PathWeaverFormal.Roth.Numbers

/-! Exact dyadic comparisons, including the threshold used in the sieve. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

def dy (k : Nat) : Real := 2^k

namespace dy
variable {k l n : Nat} {x y z : Real}
theorem cast (k : Nat) : (↑(2^k:Nat):Real)=dy k := by
  rw [R.cast_pow];rfl
theorem pos (k : Nat) : 0<dy k := R.powP (by grind only) _
theorem nn (k : Nat) : 0≤dy k := le_of_lt (pos _)
theorem one_le (k : Nat) : 1≤dy k := R.one_le_pow (by grind only) _
@[simp] theorem zero : dy 0=1 := Semiring.pow_zero _
@[simp] theorem one : dy 1=2 := Semiring.pow_one _
theorem add (k l : Nat) : dy (k+l)=dy k*dy l := Semiring.pow_add _ _ _
theorem mul (k l : Nat) : dy (k*l)=(dy k)^l := pow_mul _ _ _
theorem mono (h : k≤l) : dy k≤dy l := R.pow_mono (by grind only) h
theorem strict (h : k<l) : dy k<dy l := by
  rw [← cast,← cast,R.nat_lt]
  exact Nat.pow_lt_pow_right (by decide) h
theorem le_iff : dy k≤dy l ↔ k≤l := by
  refine ⟨fun t => Nat.le_of_not_gt (fun h => ?_),mono⟩
  have := strict h;grind only
theorem lt_iff : dy k<dy l ↔ k<l := by
  rw [LawfulOrderLT.lt_iff,le_iff,le_iff];omega
theorem upper {u v : Nat} (h : u≤2^k*v) : (u:Real)≤dy k*(v:Real) := by
  have t := R.nat_le.mpr h
  rw [Semiring.natCast_mul,cast] at t
  exact t
theorem lower {u v : Nat} (h : (u:Real)≤dy k*(v:Real)) : u≤2^k*v := by
  rw [← cast,← Semiring.natCast_mul] at h
  exact R.nat_le.mp h

theorem bernoulli (p : 0≤x) (k : Nat) : 1+(k:Real)*x ≤ (1+x)^k := by
  induction k with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero];grind only
  | succ k ih =>
    rw [Semiring.natCast_succ,Semiring.pow_succ]
    apply le_trans _ (R.mulR ih (by grind only : 0≤1+x))
    have := R.mul0 (R.nat0 k) (R.sq x)
    grind only

theorem root (p : 0≤x) (k : Nat) : ∃ y : Real, 0≤y ∧ y^(2^k:Nat)=x := by
  induction k with
  | zero => exact ⟨x,p,by rw [Nat.pow_zero,Semiring.pow_one]⟩
  | succ k ih =>
    obtain ⟨y,py,e⟩ := ih
    refine ⟨Real.sqrt y,Real.sqrt_nonneg _,?_⟩
    rw [Nat.pow_succ',pow_mul,Semiring.pow_succ (Real.sqrt y) 1,Semiring.pow_one,
      Real.sqrt_sq py,e]

theorem threshold {q b : Nat} (pq : 65536≤q) (eq : q=2^(8*b)) :
    ∃ a : Real, 127/128≤a ∧ a≤1 ∧ dy 32*a^q=1 := by
  obtain ⟨a,p,h⟩ := root (le_of_lt (R.invP (pos 32))) (8*b)
  rw [← eq] at h
  have e : dy 32*a^q=1 := by
    rw [h,Field.mul_inv_cancel (Ne.symm (ne_of_lt (pos _)))]
  have u : a≤1 := by
    apply R.of_pow (by grind only) (by omega : 0<q)
    rw [one_pow]
    apply R.cancelL (pos 32)
    rw [e,Semiring.mul_one]
    exact one_le _
  have l : dy 32 ≤ (128/127:Real)^q := by
    have t : (2:Real) ≤ (128/127:Real)^(127:Nat) := by
      have d := bernoulli (by grind only : (0:Real)≤1/127) 127
      rw [show (1:Real)+1/127=128/127 by grind only] at d
      change 1+(127:Real)*(1/127) ≤ _ at d
      grind only
    have s := R.pow_le (by grind only) t 32
    rw [← pow_mul] at s
    exact le_trans s (R.pow_mono (by clear s;grind only : (1:Real)≤128/127) (by omega))
  have v : 1 ≤ (128/127:Real)*a := by
    apply R.of_pow (R.mul0 (by grind only) p) (by omega : 0<q)
    rw [one_pow,CommSemiring.mul_pow,← e]
    exact R.mulR l (R.pow0 p _)
  exact ⟨a,by grind only,u,e⟩

end dy
end
end PathWeaverFormal.Roth
