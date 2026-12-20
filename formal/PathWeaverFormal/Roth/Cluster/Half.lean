import PathWeaverFormal.Roth.Cluster.Rows

/-! A near extremizer permits a fixed Fourier threshold of one half. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n j : Nat} [NeZero n] {S P : Source n} {B A X Y Z D : Part n}
    {r : Primitive n} {M a : Real} {t : G n}

omit [NeZero n] in
theorem remove_half (r : Primitive n) (Z : Part n)
    {f : G n → Real} (p : ∀ i, 0≤f i) :
    2*whole (r.scale Z f)≤whole (r.mask Z 2 f)+whole f := by
  unfold whole
  rw [← sm.mul,← sm.add]
  apply sm.le
  intro k _
  have nn := p k
  unfold Primitive.mask
  split
  · have := r.scale_le Z p k;grind only
  · rename_i out
    unfold Primitive.Spec at out
    have := R.mulL (by grind only : 2*(r.coeff Z k).mag≤1) nn
    unfold Primitive.scale
    grind only

theorem transfer_half (still : StillAt r Z j D 2) (dom : Dominated r A B S) (eq : P.mu=smooth A D)
    (pm : 0≤M)
    (ex : energy S B X≤(1+eps j)*M) (ey : energy S B Y≤(1+eps j)*M)
    (low : (1-7*eps j)*M≤shifted S B X Y Z t) :
    (1-17*eps j)*M≤energy P B X ∨ (1-17*eps j)*M≤energy P B Y := by
  have h := le_trans low (shifted_le r S B X Y Z t)
  have e := pair_le r S B X Y
  have cut := remove_half r Z (r.scale_nonneg X (r.scale_nonneg Y (weight0 r S B)))
  have mass : (1-15*eps j)*M≤whole (r.mask Z 2 (pair r S B X Y)) := by
    unfold pair at *
    grind only
  have prec := small j
  have tr := transmitAt r still dom eq X Y
  have w := R.mulL mass (by grind only : 0≤1-2*eps j)
  have := R.mul0 (R.sq (eps j)) (by grind only : 0≤M)
  have := ep j
  grind only

omit [NeZero n] in
theorem cap_factor {x : Real} (pm : 0≤M) (bound : x^orderK j≤2*M^orderK j) :
    x ≤ (1+eps j)*M := by
  have := ep j
  have l := absorb (j:=j) (m:=1) (v:=orderK j)
    (by rw [Nat.mul_one];exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [dy.one] at l
  apply R.of_pow (R.mul0 (by grind only) pm) (orderK_pos j)
  rw [CommSemiring.mul_pow]
  exact le_trans bound (R.mulR l (R.pow0 pm _))

end
end PathWeaverFormal.Roth.Restart.Cluster
