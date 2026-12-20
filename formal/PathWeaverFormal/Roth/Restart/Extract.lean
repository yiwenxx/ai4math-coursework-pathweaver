import PathWeaverFormal.Roth.Restart.Tangent
import PathWeaverFormal.Roth.Restart.Target

/-! An average high on X can be retained on two smaller independent sets. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Split
variable {n h d j : Nat} {τ : Type} [NeZero n] {A : Panel n τ} {U X T : Part n}

def draws (d j : Nat) := 2^(10+j)*(d+1)

theorem extract (valid : A.valid h) (ls : Loss U X d)
    (shift : ∀ i∈X, ∀ x∈T, ∀ y∈T, i-(x-y)∈U)
    (hi : 17/16≤X.avg A.value) (j : Nat) :
    ∃ (u : G n) (Y Z : Part n), Retains h (draws d j) T Y ∧ Retains h (draws d j) T Z ∧
      (1-eps j)*X.avg A.value ≤ (A.move u).mean Y Z := by
  have pv : 0<draws d j := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨u,m⟩ := lift A.value A.nonneg pv ls shift
  change X.avg A.value^draws d j ≤ dy d*(A.move u).moment T T (draws d j) at m
  have b : 1≤(A.move u).moment T T (draws d j) := by
    apply R.cancelL (dy.pos d)
    rw [Semiring.mul_one]
    have := ep j
    have := small j
    exact le_trans (absorb (j:=j) (v:=draws d j) (Nat.mul_le_mul_left _ (by omega)))
      (le_trans (R.pow_le (by grind only) (by grind only) _) m)
  obtain ⟨Y,Z,s,t,c⟩ := (A.move u).sift_mean pv valid b
  refine ⟨u,Y,Z,s,t,recover ?_ pv (m:=d+1) (Nat.le_refl _) ?_⟩
  · exact Part.avg_lo (fun _ _ => Part.avg_lo (fun _ _ => (A.move u).nonneg _))
  · rw [dy.add,dy.one,Semiring.mul_assoc]
    exact le_trans m (R.mulL c (dy.nn _))

end Split
end
end PathWeaverFormal.Roth.Restart
