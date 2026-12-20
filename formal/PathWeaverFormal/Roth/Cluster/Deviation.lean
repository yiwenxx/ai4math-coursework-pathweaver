import PathWeaverFormal.Roth.Cluster.Stable

/-! Centered moments within the witness set and two-sided counting. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n j v h d m : Nat} {S : Source n} {B W U X Y Z : Part n} {a : Real}

def close (S : Source n) (B X Y : Part n) (a : Real) :=
  ∀ y ∈ Y, a+energy S B X≤2*profile S B X y

private theorem loosen {q t : Nat} {b p : Real} (pa : 0<a)
    (h0 : 0≤b) (hk : 32*b≤(q:Real)) (pp : 0≤p)
    (bound : a*(((q:Real)*a^q)^t*p)≤a^t*(32^t*a^(t*q+1))) :
    b^t*p≤(8*a)^t := by
  apply R.cancelL (R.powP (by grind only : (0:Real)<32) t)
  rw [← Semiring.mul_assoc,← CommSemiring.mul_pow]
  apply le_trans (R.mulR (R.pow_le (by grind only) hk t) pp)
  apply R.cancelL (R.mulP pa (R.powP (R.powP pa q) t))
  rw [CommSemiring.mul_pow] at bound
  rw [Semiring.pow_succ,Nat.mul_comm t q,pow_mul] at bound
  have l := R.mulL (R.pow_le (le_of_lt pa) (show a≤8*a by grind only) t)
    (R.mul0 (R.mul0 (le_of_lt pa) (R.pow0 (R.pow0 (le_of_lt pa) q) t))
      (R.pow0 (by grind only : (0:Real)≤32) t))
  grind only

variable [NeZero n]

theorem center_moment (price : Price S B h) (bound : capAt S B W U (orderK j) m a)
    (pa : 1≤a) (pv : 0<v) (room : d+(h*upperOrder j (2*v)+2)≤m)
    (py : Y ⊆ U) (ly : Loss W Y d) (near : close S B X Y a) :
    scaleC j^(2*v)*mean Y Y (fun x y => defect S B X x y^(2*v)) ≤ (8*a)^(2*v) := by
  have pa' : 0<a := by grind only
  have p := psd S B X Y
  apply loosen pa' (le_of_lt (scaleC_pos _)) (compareK j) (p _)
  apply le_trans (extract_odd p (le_of_lt pa') _ _)
  apply R.mulL _ (R.pow0 (le_of_lt pa') _)
  apply le_trans _ (long_moment price bound pa (by omega : 0<2*v) (orderK_pos j) room py ly)
  change mean Y Y _≤mean Y Y (fun x y => F S B (x-y)^(2*v*orderK j+1))
  apply mean_le
  intro x hx y hy
  rw [Nat.mul_assoc]
  apply odd_le _ (F_nonneg _ _ _)
  have := near x hx
  have := near y hy
  unfold defect;grind only

omit [NeZero n] in
theorem infrequent {q : Nat} {C A : Real} {g : G n → G n → Real}
    (P : G n → G n → Prop) (pos : 0<A)
    (hi : C*mean Z Y g≤A)
    (lower : ∀ x ∈ Z, ∀ y ∈ Y,
      A*dy q*(@ite Real (P x y) (propDecidable _) 1 0)≤C*g x y) :
    2^q*Shell.total Z.xs (fun x => cnt Y.xs (P x))≤Z.xs.length*Y.xs.length := by
  have m0 := R.mulL hi (R.mul0 Z.s0 Y.s0)
  unfold mean at m0
  rw [CommSemiring.mul_left_comm,pair_sum,CommRing.mul_comm (Z.size*Y.size)] at m0
  have q := sm.le (xs:=Z.xs) (fun x hx => sm.le (xs:=Y.xs) (lower x hx))
  simp only [sm.mul,sm.indicator,← Roth.sm.cast] at q
  apply R.nat_le.mp
  rw [Semiring.natCast_mul,Semiring.natCast_mul,dy.cast]
  apply R.cancelL pos
  rw [← Semiring.mul_assoc]
  exact le_trans q m0

end
end PathWeaverFormal.Roth.Restart.Cluster
