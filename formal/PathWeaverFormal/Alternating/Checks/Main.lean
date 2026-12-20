import PathWeaverFormal.Alternating.Checks.Budget

/-! An explicit polylogarithmic loss at the two-thirds exponent of log N. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches Cascade

namespace Checks
noncomputable section
set_option exponentiation.threshold 512
variable {k N : Nat}

theorem at_scale (hk : 4≤k) (cap : N≤alphabet (18*k)) :
    Jsp158.h N≤alphabet (12*k+overhead k+2) :=
  use_palette hk (by unfold overhead;omega) cap (palette hk)

theorem logarithmic (large : 54≤N.log2.log2) :
    (Jsp158.h N).log2^3 ≤ N.log2^2 * (2^489*N.log2.log2^27) := by
  let q := N.log2.log2
  let t := q/18+1
  have hk : 4≤t := by unfold t q;omega
  have lo : 18*t≤q+18 := by unfold t;omega
  have hi : q+1≤18*t := by unfold t;omega
  have tq : t≤q := by unfold t q;omega
  have cap : N≤alphabet (18*t) := by
    have b := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=N.log2)) (pow2 hi)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (pow2 b)
  have ok := at_scale hk cap
  have pos : N.log2≠0 := by intro z;rw [z] at large;contradiction
  apply Nat.le_trans (Nat.pow_le_pow_left (log_le ok) 3)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le pos) 2))
  have f : 2^ell t ≤ 2*q := by
    rw [ell,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (by omega)) tq)
  have z : 2^(42+3*overhead t)≤2^489*q^27 := by
    rw [overhead,show 42+3*(140+9*ell t)=462+ell t*27 by omega,Nat.pow_add,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _))
    rw [Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_add]
    exact Nat.le_refl _
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ z)
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  apply pow2
  change (12*t+overhead t+2)*3≤q*2+(42+3*overhead t)
  omega

#print axioms at_scale
#print axioms logarithmic
end
end Checks
end PathWeaverFormal.Alternating
