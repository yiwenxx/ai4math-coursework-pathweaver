import PathWeaverFormal.Roth.Cluster.Select

/-! Counting successful rows in probability bands of width v. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Shell
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {g n h k j v s i r t d e u c D E V₀ S₀ : Nat} {S : Source n}
    {B W U V X Y H : Part n} {M a : Real}

theorem qualified (pa : 0≤a) (threshold : M^k≤dy g*a^k) (pm : 0≤M)
    (qual : ∀ x ∈ H, Qualifies S B Y a (t*v) x) :
    (M^k)^v≤dy (t+g)^v*moment S B H Y (k*v) := by
  have p : (a^k)^v≤dy (t*v)*moment S B H Y (k*v) := by
    rw [← pow_mul,← Nat.add_zero (t*v)]
    apply Restart.level_moment (a:=1) (c:=0) (by grind only) (by rw [dy.zero,one_pow,Semiring.one_mul]) pa
    rw [Semiring.one_mul]
    exact qual
  apply le_trans (R.pow_le (R.pow0 pm _) threshold _)
  rw [CommSemiring.mul_pow,dy.add,CommSemiring.mul_pow]
  rw [dy.mul] at p
  exact le_trans (R.mulL p (R.pow0 (dy.nn _) _)) (le_of_eq (by grind only))

theorem large (em : dy i≤M^k) (pay : t+g≤i)
    (hold : (M^k)^v≤dy (t+g)^v*a) : 1≤a := by
  apply R.cancelL (R.powP (dy.pos (t+g)) v)
  rw [Semiring.mul_one]
  exact le_trans (R.pow_le (dy.nn _) (le_trans (dy.mono pay) em) v) hold

theorem limit_record_pair {i' : Nat} [NeZero n] (pv : 0<v)
    (em : dy i≤M^k) (score : (M^k)^v≤dy (t+g)^v*(2*cross S B X Y^(k*v)))
    (left : energy S B X^k<dy (r+1)) (right : energy S B Y^k<dy (i'+1)) :
    2*i≤2*(t+g+1)+(r+1+(i'+1)) := by
  let z := cross S B X Y
  have pz : 0≤z^k := R.pow0 (cross_nonneg _ _ _ _) _
  have m : M^k≤dy (t+g+1)*z^k := by
    apply R.of_pow (R.mul0 (dy.nn _) pz) pv
    rw [dy.add (t+g),dy.one,Semiring.mul_assoc,CommSemiring.mul_pow,CommSemiring.mul_pow]
    have q : (2:Real)≤2^v := by
      simpa only [Semiring.pow_one] using R.pow_mono (by grind only : (1:Real)≤2) pv
    rw [pow_mul] at score
    exact le_trans score (R.mulL (R.mulR q (R.pow0 pz _)) (R.pow0 (dy.nn _) _))
  have low := le_trans em m
  have lo := R.mono low low (dy.nn _) (R.mul0 (dy.nn _) pz)
  have up := R.pow_le (R.sq z) (cauchy S B X Y) k
  rw [CommSemiring.mul_pow,CommSemiring.mul_pow] at up
  have b := le_trans up (R.mono (le_of_lt left) (le_of_lt right)
    (R.pow0 (cross_nonneg _ _ _ _) _) (dy.nn _))
  have w := R.mulL b (R.sq (dy (t+g+1)))
  apply dy.le_iff.mp
  rw [Nat.two_mul,Nat.two_mul,dy.add i,dy.add _ (r+1+(i'+1)),dy.add (t+g+1),dy.add (r+1)]
  grind only

theorem limit_record [NeZero n] (pv : 0<v)
    (em : dy i≤M^k) (score : (M^k)^v≤dy (t+g)^v*(2*cross S B X Y^(k*v)))
    (left : energy S B X^k<dy (r+1)) (right : energy S B Y^k<dy (i+1)) :
    2*i≤2*(t+g+1)+(r+1+(i+1)) :=
  limit_record_pair pv em score left right

theorem rows [NeZero n] {Z : Nat → Nat} {offset : Nat} (p : Price S B h)
    (cap : ∀ s, s≤D → ∀ H : Part n, H ⊆ U → Loss W H s → energy S B H^k<dy (Z s+offset+1))
    (uw : U.xs.length ≤ 2*W.xs.length)
    (st : Window Z E D S₀ V₀ 8192 u d e v)
    (pv : 0<v) (pk : 0<k) (room : c+(h*(k*v)+2)≤e)
    (ly : Loss W Y c) (sy : Y ⊆ U) (pm : 0≤M)
    (em : dy (Z d+offset) ≤ M^k) (pa : 0≤a) (threshold : M^k≤dy 8192*a^k) :
    Layers Y.xs U.xs (fun x y => a≤F S B (x-y)) u v := by
  intro t pt
  change cnt U.xs (Qualifies S B Y a (t*v))≤_
  rcases st.slope t pt with late|⟨s,sm,le,gap⟩
  · apply Nat.le_trans (cnt_le _ _)
    apply Nat.le_trans uw
    apply Nat.le_trans (Nat.mul_le_mul_left 2 ly)
    rw [← Nat.mul_assoc,← Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply Classical.byContradiction
  intro no
  have jump := Nat.lt_of_not_ge no
  let H := U.keep (Qualifies S B Y a (t*v)) (Nat.lt_of_le_of_lt (Nat.zero_le _) jump)
  have sH : H ⊆ U := Sift.sub_pick _ _
  have score := qualified (H:=H) (t:=t) (v:=v) (S:=S) (B:=B) (Y:=Y)
    pa threshold pm (fun x hx => (Part.kept.mp hx).2)
  have big := large em (by omega) score
  obtain ⟨X',Y',⟨subX,hX⟩,⟨subY,hY⟩,mean⟩ := sift_mean (Nat.mul_pos pk pv) p big

  have ll : Loss W X' s := ly.combine (Y:=H) hX (Nat.le_of_lt jump) (by omega)
  have rr : Loss W Y' e := (ly.trans hY).more room
  have lft := cap s (Nat.le_trans sm st.cap) _ (Part.trans subX sH) ll
  have rgt := cap e st.cap _ (Part.trans subY sy) rr
  rw [st.stable] at rgt
  have := limit_record pv em (le_trans score
    (R.mulL mean (R.pow0 (dy.nn _) _))) lft rgt
  omega

end
end PathWeaverFormal.Roth.Restart.Cluster
