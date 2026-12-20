import PathWeaverFormal.Roth.Cluster.Tilt
import PathWeaverFormal.Roth.Cluster.Bands

/-! Empirical translation at exponential error using a large centered moment. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Shell Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n h j D d v m e : Nat} [NeZero n]
  {S : Source n} {B W V U T X Y Z : Part n} {a : Real}

def test (S : Source n) (B : Part n) (j : Nat) (a : Real) (x y : G n) :=
  bar j*a≤F S B (x-y)
def fails (S : Source n) (B X : Part n) (j : Nat) (a : Real) (x : G n) :=
  ¬(1-2*eps j)*a≤profile S B X x

theorem errors (price : Price S B h) (bound : capAt S B W U (orderK j) D a)
    (pa : 1≤a) (pv : 0<v) (room : d+(h*upperOrder j (2*v)+2)≤D)
    (py : Y ⊆ U) (ly : Loss W Y d) (near : close S B X Y a) :
    2^(2*v)*total Y.xs (fun x => cnt Y.xs (fun y => ¬test S B j a x y)) ≤
      Y.xs.length*Y.xs.length := by
  let r := 2*v
  let g (x y) := defect S B X x y^r
  have pos : 0<8*a := by grind only
  have est := center_moment price bound pa pv room py ly near
  apply infrequent _ (R.powP pos r) (g:=g) est
  intro x hx y hy
  split
  next miss =>
    rw [Semiring.mul_one]
    have l : 1/4*eps j*a ≤ -(defect S B X x y) := by
      have := near x hx
      have := near y hy
      unfold test bar at miss
      unfold defect
      grind only
    have e : 8*a*2≤scaleC j*(-defect S B X x y) := by
      apply le_trans _ (R.mulL l (le_of_lt (scaleC_pos j)))
      rw [show scaleC j*(1/4*eps j*a)=1/4*(scaleC j*eps j)*a by grind only,scaleC_cancel]
      grind only
    have z := R.pow_le (by grind only : 0≤8*a*2) e r
    rw [CommSemiring.mul_pow,CommSemiring.mul_pow (scaleC j),show (-defect S B X x y)^r=defect S B X x y^r by
      unfold r;rw [pow_mul,pow_mul,show (-defect S B X x y)^2=defect S B X x y^2 by grind only]] at z
    exact z
  next =>
    rw [Semiring.mul_zero]
    exact R.mul0 (R.pow0 (le_of_lt (scaleC_pos _)) _) (High.even _)

theorem exceptions (price : Price S B h) (bound : capAt S B W U (orderK j) D a)
    (pa : 1≤a) (pv : 0<v) (room : d+(h*upperOrder j (2*v)+2)≤D)
    (py : Y ⊆ U) (ly : Loss W Y e) (limit : e+(10+j)≤d)
    (near : close S B X Y a) (lo : a≤energy S B X) (hi : energy S B X≤(1+eps j)*a) :
    2^(10+j)*cnt U.xs (All.heavy Y.xs (test S B j a) (fails S B X j a) v) ≤ Y.xs.length := by
  let H := All.heavy Y.xs (test S B j a) (fails S B X j a) v
  apply Nat.le_of_not_gt
  intro no
  have pos : 0<cnt U.xs H := Nat.pos_of_mul_pos_left (Nat.lt_trans Y.pos no)
  let R := U.keep H pos
  have sub : R ⊆ U := fun _ hz => (Part.kept.mp hz).1
  have cap : Loss W R d := (ly.trans (show Loss Y R (10+j) from Nat.le_of_lt no)).more limit
  have t := low_rows price bound pa (by omega : 0<2*v) room py (ly.more (by omega))
    near lo sub cap hi (by
      intro x hx
      have f := (Part.kept.mp hx).2.1
      unfold fails at f
      grind only)
  have l := sum_on R.xs (fun _ => Y.xs.length) (fun x => 2^v*cnt Y.xs (test S B j a x))
    (fun _ hx => Nat.le_of_lt (Part.kept.mp hx).2.2)
  rw [total_const,total_mul] at l
  have q := Nat.mul_le_mul_left (2^v) l
  rw [← Nat.mul_assoc (2^v) (2^v),← Nat.pow_add,← Nat.two_mul] at q
  have r := Nat.le_of_mul_le_mul_right (Nat.le_trans q (Nat.le_trans t (Nat.le_of_eq (Nat.one_mul _).symm))) (Nat.mul_pos R.pos Y.pos)
  have u := Nat.pow_le_pow_right (by decide : 0<2) pv
  omega

omit [NeZero n] in
theorem account (lx : Loss W Y d) (uw : U.xs.length≤2*W.xs.length)
    (raw : T.xs.length*Y.xs.length^m≤2*(U.xs.length^m*Z.xs.length)) :
    Loss T Z (1+(d+1)*m) := by
  have cap : U.xs.length≤2^(d+1)*Y.xs.length := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans uw (Nat.mul_le_mul_left _ lx)
  unfold Loss
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := m) Y.pos)
  apply Nat.le_trans raw
  apply Nat.le_trans (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right Z.xs.length (Nat.pow_le_pow_left cap _)))
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_add,Nat.pow_one]
  exact Nat.le_of_eq (by ac_rfl)

omit [NeZero n] in
theorem pay (f : G n → Real) (p : 0≤a) (nn : ∀ x, 0≤f x)
    (miss : 2^(10+j)*cnt Y.xs (fun x => ¬a≤f x)≤3*Y.xs.length) :
    (1-3*eps j)*a ≤ Y.avg f := by
  let k := cnt Y.xs (fun x => ¬a≤f x)
  have l : Y.size*a≤Y.size*Y.avg f+(k:Real)*a := by
    unfold k
    rw [Part.mean,← sm.indicator,← sm.right,← sm.add]
    apply sm.above
    intro x _
    split
    · have := nn x;grind only
    · grind only
  have s : dy (10+j)*(k:Real) ≤ 3*Y.size := by
    have b := R.nat_le.mpr miss
    rw [Semiring.natCast_mul,dy.cast,Semiring.natCast_mul] at b
    exact b
  have g := R.mulL (R.mulR s p) (le_of_lt (ep j))
  rw [show eps j*(dy (10+j)*(k:Real)*a)=dy (10+j)*eps j*(k:Real)*a by grind only,
    cancel,Semiring.one_mul] at g
  apply R.cancelL Y.sp
  grind only

end
end PathWeaverFormal.Roth.Restart.Cluster
