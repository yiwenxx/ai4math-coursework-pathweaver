import PathWeaverFormal.Roth.Restart.Crop

/-! Empirical smoothing at error 1/(1024·2ʲ). -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n j e D u : Nat} {A : Source n} {B W V U T X Y Z : Part n} {M a : Real}
def cost (D j u : Nat) := 1+(D+1)*trialsAt j u

def shifted (A : Source n) (B X Y Z : Part n) (t : G n) :=
  Z.avg (fun z => X.avg (fun x => Y.avg (fun y => F A B (x-y+(z-t)))))

private theorem loss (lx : Loss W Y D) (uw : U.xs.length≤2*W.xs.length)
    (raw : T.xs.length*Y.xs.length^(trialsAt j u)≤
      2*(U.xs.length^(trialsAt j u)*Z.xs.length)) :
    Loss T Z (cost D j u) := by
  have cap : U.xs.length≤2^(D+1)*Y.xs.length := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans uw (Nat.mul_le_mul_left _ lx)
  unfold Loss cost
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := trialsAt j u) Y.pos)
  apply Nat.le_trans raw
  apply Nat.le_trans (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right Z.xs.length (Nat.pow_le_pow_left cap _)))
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_add,Nat.pow_one]
  exact Nat.le_of_eq (by ac_rfl)

private theorem pay {α : Type} (xs : List α) (f : α → Real) (t : Real)
    (pf : ∀ x, 0≤f x) :
    (xs.length:Real)*t ≤ sm xs f + (cnt xs (fun x => ¬t≤f x):Real)*t := by
  rw [← sm.indicator,← sm.right,← sm.add]
  apply sm.above
  intro x _
  split
  · have := pf x;grind only
  · grind only

theorem paid (X Y : Part n) (f : G n → G n → Real) {t : Real}
    (pt : 0≤t) (pf : ∀ x y, 0≤f x y)
    (rare : (1024*2^j)*Shell.total X.xs (fun x => cnt Y.xs (fun y => ¬t≤f x y)) ≤
      3*(X.xs.length*Y.xs.length)) :
    (1-3*eps j)*t ≤ X.avg (fun x => Y.avg (f x)) := by
  let k := Shell.total X.xs (fun x => cnt Y.xs (fun y => ¬t≤f x y))
  let m := X.size*Y.size
  let e := X.avg (fun x => Y.avg (f x))
  have l : m*t≤m*e+(k:Real)*t := by
    unfold e m k
    rw [pair_sum,Semiring.mul_assoc,Roth.sm.cast,← sm.right,← sm.add]
    exact sm.above (fun x _ => pay Y.xs (f x) t (pf x))
  have s : dy (10+j)*(k:Real) ≤ 3*m := by
    have a := R.nat_le.mpr rare
    rw [show 1024*2^j=2^(10+j) from (Nat.pow_add 2 10 j).symm] at a
    rw [Semiring.natCast_mul,dy.cast,Semiring.natCast_mul,Semiring.natCast_mul] at a
    exact a
  have g := R.mulL (R.mulR s pt) (le_of_lt (ep j))
  rw [show eps j*(dy (10+j)*(k:Real)*t)=dy (10+j)*eps j*(k:Real)*t by grind only,
    cancel,Semiring.one_mul] at g
  apply R.cancelL (show 0<m from R.mulP X.sp Y.sp)
  change m*((1-3*eps j)*t)≤m*e
  grind only

theorem smooth_crop [NeZero n] (hu : 0<u) (ju : j≤u) (lim : e≤D) (pm : 0≤M) (pa : 0≤a)
    (c : Crop A B W V U e j u M a X Y)
    (uw : U.xs.length≤2*W.xs.length)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z t, Z ⊆ T ∧ Loss T Z (cost D j u) ∧
      (1-3*eps j)*(a*M) ≤ shifted A B X Y Z t := by
  let P := fun x y => a*M≤F A B (x-y)
  let act := fun z y : G n => y+z
  let tr := fun z t x : G n => x+(z-t)
  have inj (s : G n) : Function.Injective (fun x => x+s) := by
    intro x y h;grind only
  obtain ⟨zs,sub,nd,small,t,ht,all⟩ :=
    translationsAt j ju X.xs U.xs Y.xs U.xs T.xs P act tr X.pos Y.pos T.pos hu X.nd Y.nd T.nd
      (fun z hz y hy => plus y (c.py hy) z hz) (fun z _ => inj z)
      (fun z hz t ht => ⟨inj _,fun x hx => diff x (c.px hx) z hz t ht,by
        intro x _ y _ y' _ h
        unfold act at h
        unfold P tr
        rw [show x+(z-t)-y'=x-y by grind only]⟩)
      c.levels c.hit
  let Z : Part n := ⟨zs,nd,List.length_pos_of_mem ht⟩
  refine ⟨Z,t,sub,loss (c.ly.more lim) uw small,Part.avg_lo ?_⟩
  intro z hz
  apply paid X Y (fun x y => F A B (x-y+(z-t))) (R.mul0 pa pm)
    (fun _ _ => F_nonneg _ _ _)
  have good := all z hz
  unfold P tr at good
  simp only [show ∀ x y : G n, x+(z-t)-y=x-y+(z-t) from by intros;grind only] at good
  exact good

end
end PathWeaverFormal.Roth.Restart
