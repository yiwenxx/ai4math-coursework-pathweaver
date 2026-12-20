import PathWeaverFormal.Roth.Refine.Shift

/-! From the joint record to a spectral set of shifts. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n b l j d v D : Nat} [NeZero n] {S : Source n}
    {B A X W V U T : Part n} {a : Real} {r : Primitive n}

theorem send_shift {budget : Nat} {Z : Nat → Nat} {offset : Nat} (price : Price S B (ht j))
    (bounds : ∀ t, t≤D → ∀ H : Part n, H ⊆ U → Loss W H t →
      energy S B H^orderK l<dy (Z t+offset+1))
    (uw : U.xs.length≤2*W.xs.length) (inc : V ⊆ U)
    (win : Bend Z (Joint.floor l) D (spaceFor l j*v) d)
    (incr : ∀ i j, i≤j → Z i≤Z j)
    (cost : (l+1)*unitCost b j≤budget) (enough : accuracy l j+3≤v)
    (hv : reserved l≤v) (hd : D≤lastBudget b)
    (sx : X ⊆ V) (lx : Loss W X d)
    (record : dy (Z d+offset)≤energy S B X^orderK l) (pa : 17/16≤energy S B X)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z Y t, Z ⊆ T ∧ Loss T Z budget ∧ Y ⊆ V ∧ Loss W Y (d+spaceFor l j*v) ∧
      energy S B Y≤(1+eps l)*energy S B X ∧
      (1-7*eps l)*energy S B X≤shifted S B Y X Z t := by
  let k := orderK l
  let e := d+spaceFor l j*v
  have le : e≤D := win.small (Nat.two_pow_pos _)
  have pv := Nat.lt_of_lt_of_le (reserve_pos l) hv
  have room := Cluster.room (d:=d) (j:=j) (Nat.le_refl (d+spaceFor l j*v))
    (Nat.le_trans (reserve_least l) hv)
  have pay : Joint.floor l*(spaceFor l j*v)≤D := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ (Z d)))
    (Nat.le_trans (Nat.le_add_left _ _) win.room)
  let M := energy S B X
  have nn : 0≤M := cross_nonneg _ _ _ _
  have keep := kept pa (show (1-eps l)*M≤M by
    have := R.mul0 (le_of_lt (ep l)) nn;grind only)
  have big := le_trans keep.1 keep.2
  obtain ⟨Y,sy,ly,near⟩ := keep_high price l big
  have sub := Part.trans sy sx
  have loss := lx.trans ly
  have cap (H : Part n) (sub : H ⊆ U) (l : Loss W H e) : energy S B H^k≤2*M^k := by
    have h := bounds e le _ sub l
    unfold e at h
    rw [win.stable (Nat.two_pow_pos _) incr,dy.add (Z d+offset),dy.one,CommRing.mul_comm] at h
    exact le_trans (le_of_lt h) (R.mulL record (by grind only))
  have bound : capAt S B W U k e ((1-2*delta l)*M) := fun H p l => lowered nn (cap H p l)
  have ord : k*v≤upperOrder l (2*v) := by
    unfold upperOrder k
    rw [Nat.mul_comm (orderK l),Nat.mul_assoc]
    omega
  have len := Nat.mul_le_mul_left (ht j) ord
  have layers (p : Nat) := all_rows (p₀:=p) price bounds uw win pv (by unfold e;omega : d+fee (ht j) l+(ht j*(k*v)+2)≤e)
    loss (Part.trans sub inc) nn record (R.mul0 (le_of_lt (bar_pos l)) (by grind only)) (threshold l nn)
  obtain ⟨Z,t,s,lz,w⟩ := keep_mean_at price bound keep.1 keep.2 (premium l nn) pv room inc sub loss
    (Nat.le_refl _) near cost enough hv hd le pay layers uw plus diff
  exact ⟨Z,Y,t,s,lz,sub,loss.more (by omega),cap_factor (j:=l) nn
    (cap Y (Part.trans sub inc) (loss.more (by omega))),le_trans (success l nn) w⟩

theorem send {Z : Nat → Nat} {offset : Nat} (price : Price S B (ht j))
    (bounds : ∀ t, t≤D → ∀ H : Part n, H ⊆ U → Loss W H t →
      energy S B H^orderK l<dy (Z t+offset+1))
    (uw : U.xs.length≤2*W.xs.length) (inc : V ⊆ U)
    (win : Bend Z (Joint.floor l) D (spaceFor l j*v) d)
    (incr : ∀ i j, i≤j → Z i≤Z j)
    (hl : l≤fineMesh b) (pl : l=0 ∨ l=fineMesh b)
    (hj : j≤b) (hv : reserved l≤v) (hd : D≤lastBudget b)
    (sx : X ⊆ V) (lx : Loss W X d)
    (record : dy (Z d+offset)≤energy S B X^orderK l) (pa : 17/16≤energy S B X)
    (dom : Dominated r A B S)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z, Z ⊆ T ∧ Loss T Z (payment b j) ∧
      ∀ D' (P : Source n), StillAt r Z l D' 2 → P.mu=smooth A D' →
        ∃ I, I ⊆ V ∧ Loss W I (d+spaceFor l j*v) ∧ (1-17*eps l)*energy S B X≤energy P B I := by
  obtain ⟨Z,Y,t,s,lz,sub,loss,ey,w⟩ := send_shift price bounds uw inc win incr
    (payment_le hl) (moderate pl hj hv) hv hd sx lx record pa plus diff
  refine ⟨Z,s,lz,fun D' P still eq => ?_⟩
  let M := energy S B X
  have nn : 0≤M := cross_nonneg _ _ _ _
  have ex : energy S B X≤(1+eps l)*M := by
    have := R.mul0 (le_of_lt (ep l)) nn
    change M≤_
    grind only
  rcases transfer_half still dom eq nn ey ex w with g|g
  · exact ⟨Y,sub,loss,g⟩
  · exact ⟨X,sx,lx.more (by omega),g⟩

end
end PathWeaverFormal.Roth.Restart.Refine
