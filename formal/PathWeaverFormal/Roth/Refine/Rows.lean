import PathWeaverFormal.Roth.Refine.Moments

/-! Row counts at all resolutions, using a separate moment for each tail. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster Shell
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {g n h k j v s i r t d e u c D A q b l w p₀ : Nat} {S : Source n}
    {B W U V X Y H : Part n} {M a : Real}

theorem all_rows [NeZero n] {Z : Nat → Nat} {offset : Nat} (p : Price S B (ht j))
    (cap : ∀ s, s≤D → ∀ H : Part n, H ⊆ U → Loss W H s →
      energy S B H^orderK l<dy (Z s+offset+1))
    (uw : U.xs.length ≤ 2*W.xs.length)
    (st : Bend Z (Joint.floor l) D (spaceFor l j*v) d)
    (pv : 0<v) (room : c+(ht j*(orderK l*v)+2)≤d+spaceFor l j*v)
    (ly : Loss W Y c) (sy : Y ⊆ U) (pm : 0≤M)
    (em : dy (Z d+offset) ≤ M^orderK l) (pa : 0≤a) (threshold : M^orderK l≤dy 8192*a^orderK l)
    (cut : p₀≤l) :
    Layers Y.xs U.xs (fun x y => a≤F S B (x-y)) (weight l j p₀) (band v p₀) := by
  intro t pt
  change cnt U.xs (Qualifies S B Y a (t*band v p₀))≤_
  let T := t*(band v p₀*weight l j p₀)
  by_cases late : c+1≤T
  · apply Nat.le_trans (cnt_le _ _)
    apply Nat.le_trans uw
    apply Nat.le_trans (Nat.mul_le_mul_left 2 ly)
    rw [← Nat.mul_assoc,← Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) late)
  have pw := Nat.mul_pos (show 0<spaceFor l j from Nat.two_pow_pos _) pv
  obtain ⟨q,r,hq,small,sq,left,right,le,back,front⟩ :=
    choose_cut st pw (Nat.two_pow_pos p₀)
      (Nat.pow_le_pow_right (by decide) (by omega)) (by
        change 2^19≤_
        exact Nat.pow_le_pow_right (by decide) (by omega)) pt
      (show T=_ from layer_eq cut) (by omega)
  apply Classical.byContradiction
  intro no
  have jump := Nat.lt_of_not_ge no
  let H := U.keep (Qualifies S B Y a (t*band v p₀)) (Nat.lt_of_le_of_lt (Nat.zero_le _) jump)
  have sH : H ⊆ U := Sift.sub_pick _ _
  have score := qualified (H:=H) (t:=q/8+1) (v:=q*v) (S:=S) (B:=B) (Y:=Y)
    pa threshold pm (fun x hx => Nat.le_trans (Part.kept.mp hx).2
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (lift_order sq))))
  have big := large em (by omega) score
  have pqv := Nat.mul_pos (by omega : 0<q) pv
  obtain ⟨X',Y',⟨subX,hX⟩,⟨subY,hY⟩,mean⟩ := sift_mean (Nat.mul_pos (orderK_pos l) pqv) p big
  have cost := enlarge room (by rw [space_eq];omega) (by omega : 1≤q)
  have ll : Loss W X' r := ly.combine (Y:=H) hX (Nat.le_of_lt jump) (by unfold T at le;omega)
  have rr : Loss W Y' (d+q*(spaceFor l j*v)) := (ly.trans hY).more cost
  have lft := cap r left _ (Part.trans subX sH) ll
  have rgt := cap _ right _ (Part.trans subY sy) rr
  have := limit_record_pair pqv em (le_trans score
    (R.mulL mean (R.pow0 (dy.nn _) _))) lft rgt
  omega

end
end PathWeaverFormal.Roth.Restart.Refine
