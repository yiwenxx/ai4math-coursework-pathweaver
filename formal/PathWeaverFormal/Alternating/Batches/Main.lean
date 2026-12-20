import PathWeaverFormal.Alternating.Batches.Scale

/-! An upper bound with a cube-root secondary term in log log N.
The exponent 2/3 of log N is unchanged. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Cascade

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {N : Nat}

theorem at_scale (hk : 16≤k) (cap : N≤alphabet (18*k)) :
    ∃ r, (42+3*r)^3≤4096000000*k*(ell k)^2 ∧ Jsp158.h N≤alphabet (12*k+r+2) := by
  obtain ⟨t,T,p,b⟩ := select hk
  have pt := p.pt
  refine ⟨220*T,?_,use_palette p.large (by omega) cap p.finish⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (show 42+3*(220*T)≤800*T by omega) 3)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [← Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.le_refl _

theorem logarithmic (large : 270≤N.log2.log2) :
    ∃ R, R^3≤4096000000*N.log2.log2*(N.log2.log2.log2+1)^2 ∧
      (Jsp158.h N).log2^3 ≤ N.log2^2 * 2^R := by
  let q := N.log2.log2
  let t := q/18+1
  have hk : 16≤t := by unfold t q;omega
  have lo : 18*t≤q+18 := by unfold t;omega
  have hi : q+1≤18*t := by unfold t;omega
  have tq : t≤q := by unfold t q;omega
  have cap : N≤alphabet (18*t) := by
    have b := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=N.log2)) (pow2 hi)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (pow2 b)
  obtain ⟨r,cost,ok⟩ := at_scale hk cap
  have pos : N.log2≠0 := by intro z;rw [z] at large;contradiction
  have le : t.log2≤q.log2 := by
    have nz : q≠0 := by unfold q;omega
    exact (Nat.le_log2 nz).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) tq)
  refine ⟨42+3*r,Nat.le_trans cost (Nat.mul_le_mul (Nat.mul_le_mul_left _ tq)
    (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)),?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (log_le ok) 3)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le pos) 2))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  apply pow2
  change (12*t+r+2)*3≤q*2+(42+3*r)
  omega

#print axioms at_scale
#print axioms logarithmic
end
end Batches
end PathWeaverFormal.Alternating
