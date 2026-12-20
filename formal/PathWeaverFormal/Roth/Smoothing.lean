import PathWeaverFormal.Roth.Crop

/-! The large family of common translations in real normalization. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n q i b h u : Nat} {A B W V U T X Y Z : Part n} {M a : Real}

def cost (q u : Nat) := 1+(allowance q+1)*observations u

def shifted (A B X Y Z : Part n) (t : G n) :=
  Z.avg (fun z => X.avg (fun x => Y.avg (fun y => F A B (x-y+(z-t)))))

structure Smoothed (A B W V T : Part n) (q u h : Nat) (M a : Real)
    (X Y Z : Part n) (t : G n) : Prop where
  px : X ⊆ V
  pz : Z ⊆ T
  lx : Loss W X (allowance q)
  lz : Loss T Z (cost q u)
  ex : energy A B X ≤ dy h*M
  ey : energy A B Y ≤ dy h*M
  lower : 1021/1024*(a*M) ≤ shifted A B X Y Z t

private theorem loss (lx : Loss W Y (allowance q)) (uw : U.xs.length≤2*W.xs.length)
    (raw : T.xs.length*Y.xs.length^(observations u)≤
      2*(U.xs.length^(observations u)*Z.xs.length)) :
    Loss T Z (cost q u) := by
  have cap : U.xs.length≤2^(allowance q+1)*Y.xs.length := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans uw (Nat.mul_le_mul_left _ lx)
  unfold Loss cost
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := observations u) Y.pos)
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
    (rare : 1024*Shell.total X.xs (fun x => cnt Y.xs (fun y => ¬t≤f x y)) ≤
      3*(X.xs.length*Y.xs.length)) :
    1021/1024*t ≤ X.avg (fun x => Y.avg (f x)) := by
  let k := Shell.total X.xs (fun x => cnt Y.xs (fun y => ¬t≤f x y))
  let m := X.size*Y.size
  let e := X.avg (fun x => Y.avg (f x))
  have l : m*t≤m*e+(k:Real)*t := by
    unfold e m k
    rw [pair_sum,Semiring.mul_assoc,Roth.sm.cast,← sm.right,← sm.add]
    exact sm.above (fun x _ => pay Y.xs (f x) t (pf x))
  have s : 1024*(k:Real) ≤ 3*m := by
    have a := R.nat_le.mpr rare
    simp only [Semiring.natCast_mul] at a
    exact a
  have := R.mulR s pt
  apply R.cancelL (show 0<m from R.mulP X.sp Y.sp)
  change m*(1021/1024*t)≤m*e
  grind only

theorem smooth_crop [NeZero n] (pq : 65536≤q) (hb : 8≤b)
    (reg : Regime q b u h M a) (c : Crop A B W V U q u h M a X Y)
    (uw : U.xs.length≤2*W.xs.length)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z t, Smoothed A B W V T q u h M a X Y Z t := by
  obtain ⟨hu,hm,ha,_⟩ := regime_size pq hb reg
  let P := fun x y => a*M≤F A B (x-y)
  let act := fun z y : G n => y+z
  let tr := fun z t x : G n => x+(z-t)
  have inj (s : G n) : Function.Injective (fun x => x+s) := by
    intro x y h;grind only
  obtain ⟨zs,sub,nd,small,t,ht,all⟩ :=
    translations X.xs U.xs Y.xs U.xs T.xs P act tr X.pos Y.pos T.pos hu X.nd Y.nd T.nd
      (fun z hz y hy => plus y (c.py hy) z hz) (fun z _ => inj z)
      (fun z hz t ht => ⟨inj _,fun x hx => diff x (c.px hx) z hz t ht,by
        intro x _ y _ y' _ h
        unfold act at h
        unfold P tr
        rw [show x+(z-t)-y'=x-y by grind only]⟩)
      c.levels c.hit
  let Z : Part n := ⟨zs,nd,List.length_pos_of_mem ht⟩
  refine ⟨Z,t,c.px,sub,c.lx,loss c.ly uw small,c.ex,c.ey,Part.avg_lo ?_⟩
  intro z hz
  apply paid X Y (fun x y => F A B (x-y+(z-t))) (R.mul0 (le_of_lt ha) (by grind only))
    (fun _ _ => F_nonneg _ _ _)
  have good := all z hz
  unfold P tr at good
  simp only [show ∀ x y : G n, x+(z-t)-y=x-y+(z-t) from by intros;grind only] at good
  exact good

#print axioms smooth_crop
end
end PathWeaverFormal.Roth
