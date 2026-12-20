import PathWeaverFormal.Roth.Restart.Record

/-! A numerical certificate shared by coarse and fine meshes. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n h k D d e v l u j s c z t : Nat} {A : Source n} {B W V U X Y H : Part n}
  {a M : Real}

/-- d and e are the current and next loss. At each probability level one
either pays for all of e, or goes back to a smaller admissible loss s. -/
structure Slice (Z : Nat → Nat) (h k c u v d e : Nat) : Prop where
  pos : 0<v
  pow : ∃ i, v=2^i
  start : 0<Z d
  room : d+(h*v+2)+(h*v+2) ≤ e
  forward : Z e < Z d+k
  factor : ∃ t, 0<t ∧ k=v*t ∧ ∀ j, 0<j → e≤j*u ∨
    ∃ s, s≤e ∧ e≤s+j*u ∧ (j+c)*t≤Z d ∧
      (j+c+1)*(2*t)+(Z s+1+(Z e+1))<2*Z d

def Qualifies (A : Source n) (B Y : Part n) (T : Real) (j : Nat) (x : G n) :=
  Y.xs.length ≤ 2^j*cnt Y.xs (fun y => T≤F A B (x-y))

private theorem row (v : Nat) (p : 0≤a) {x : G n} (hit : Qualifies A B Y a j x) :
    a^v ≤ dy j * Y.avg (fun y => F A B (x-y)^v) := by
  let P := fun y => a≤F A B (x-y)
  have avg : (↑(cnt Y.xs P):Real)*a^v ≤ sm Y.xs (fun y => F A B (x-y)^v) := by
    rw [← sm.indicator,← sm.right]
    apply sm.le
    intro y _
    split
    · rename_i t
      rw [Semiring.one_mul]
      exact R.pow_le p t _
    · rw [Semiring.zero_mul]
      exact R.pow0 (F_nonneg _ _ _) _
  apply R.cancelL Y.sp
  rw [show Y.size*(dy j*Y.avg (fun y => F A B (x-y)^v))=
    dy j*(Y.size*Y.avg (fun y => F A B (x-y)^v)) by grind only,Part.mean]
  apply le_trans (R.mulR (dy.upper hit) (R.pow0 p _))
  rw [Semiring.mul_assoc]
  exact R.mulL avg (dy.nn _)

theorem level_moment (p : 0≤a) (eq : dy c*a^v=1) (pm : 0≤M)
    (qual : ∀ x ∈ H, Qualifies A B Y (a*M) j x) :
    M^v ≤ dy (j+c)*moment A B H Y v := by
  have g : (a*M)^v ≤ dy j*moment A B H Y v := by
    unfold moment
    rw [← Part.avg_mul]
    exact Part.avg_lo (fun x hx => row v (R.mul0 p pm) (qual x hx))
  rw [CommSemiring.mul_pow] at g
  have h := R.mulL g (dy.nn c)
  rw [← Semiring.mul_assoc,eq,Semiring.one_mul,← Semiring.mul_assoc,← dy.add,Nat.add_comm] at h
  exact h

private theorem big_level (pt : 0<t) (pm : 0≤M)
    (em : dy z≤M^(v*t)) (pay : (j+c)*t≤z)
    (hold : M^v≤dy (j+c)*a) : 1≤a := by
  have cut : dy (j+c)≤M^v := by
    apply R.of_pow (R.pow0 pm _) pt
    rw [← dy.mul,← pow_mul]
    exact le_trans (dy.mono pay) em
  apply R.cancelL (dy.pos (j+c))
  rw [Semiring.mul_one]
  exact le_trans cut hold

variable [NeZero n]
private theorem beyond {i r w : Nat} (pm : 0≤M)
    (em : dy i ≤ M^(v*t))
    (m : M^v ≤ dy (j+c)*(2*cross A B X Y^v))
    (left : energy A B X^(v*t)<dy (r+1))
    (right : energy A B Y^(v*t)<dy (w+1)) :
    2*i ≤ (j+c+1)*(2*t)+(r+1+(w+1)) := by
  let E := cross A B X Y
  let K := v*t
  have a : M^v≤dy (j+c+1)*E^v := by
    rw [dy.add,dy.one,Semiring.mul_assoc];exact m
  have g : dy (2*i)≤M^(v*(2*t)) := by
    rw [Nat.two_mul,dy.add,Nat.two_mul,Nat.mul_add,Semiring.pow_add]
    exact R.mono em em (dy.nn _) (R.pow0 pm _)
  have e1 : M^(v*(2*t))≤dy ((j+c+1)*(2*t))*(E*E)^K := by
    have l := R.pow_le (R.pow0 pm v) a (2*t)
    rw [CommSemiring.mul_pow,← dy.mul,← pow_mul,← pow_mul] at l
    have eq : E^(v*(2*t))=(E*E)^K := by
      rw [show v*(2*t)=2*K from Nat.mul_left_comm _ _ _,pow_mul,
        Semiring.pow_succ E 1,Semiring.pow_one]
    rwa [eq] at l
  have e2 : (E*E)^K ≤ dy (r+1+(w+1)) := by
    apply le_trans (R.pow_le (R.sq E) (cauchy A B X Y) K)
    rw [CommSemiring.mul_pow,dy.add]
    exact R.mono (le_of_lt left) (le_of_lt right)
      (R.pow0 (cross_nonneg _ _ _ _) _) (dy.nn _)
  apply dy.le_iff.mp
  rw [dy.add]
  exact le_trans (le_trans g e1) (R.mulL e2 (dy.nn _))

theorem layers (p : Price A B h)
    (flat : Flat A B W V U h k D) (uw : U.xs.length ≤ 2*W.xs.length)
    (st : Slice (Record.value A B W V h k) h k c u v d e) (lim : e≤D)
    (lx : Loss W X (d+(h*v+2))) (ly : Loss W Y (d+(h*v+2)))
    (sy : Y ⊆ V) (pm : 0≤M) (em : dy (Record.value A B W V h k d) ≤ M^k)
    (pa : 0≤a) (eq : dy c*a^v=1) :
    Empirical.Layers X.xs U.xs Y.xs (fun x y => a*M ≤ F A B (x-y)) u := by
  intro j jp
  change cnt U.xs (Qualifies A B Y (a*M) j) ≤ 2^(j*u)*X.xs.length
  have room := st.room
  obtain ⟨t,pt,rfl,gaps⟩ := st.factor
  rcases gaps j jp with late|⟨s,sm,le,pay,gap⟩
  · apply Nat.le_trans (cnt_le _ _)
    apply Nat.le_trans uw
    apply Nat.le_trans (Nat.mul_le_mul_left 2 lx)
    rw [← Nat.mul_assoc,← Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · apply Classical.byContradiction
    intro no
    have jump := Nat.lt_of_not_ge no
    let H := U.keep (Qualifies A B Y (a*M) j) (Nat.lt_of_le_of_lt (Nat.zero_le _) jump)
    have sH : H ⊆ U := Sift.sub_pick _ _
    have score := level_moment (H := H) pa eq pm
      (j := j) (Y := Y) (A := A) (B := B) (fun x hx => (Part.kept.mp hx).2)
    have big := big_level pt pm em pay score
    obtain ⟨X',Y',⟨subX,hX⟩,⟨subY,hY⟩,mean⟩ := sift_mean st.pos p big
    have ll : Loss W X' s := lx.combine (Y := H) hX (Nat.le_of_lt jump) (by omega)
    have rr : Loss W Y' e := (ly.trans hY).more room
    have lft := Record.cap (k:=v*t) p (Part.trans subX sH) ll
    rw [flat s (by omega)] at lft
    exact Nat.not_le_of_lt gap (beyond pm em (le_trans score (R.mulL mean (dy.nn _)))
      lft (Record.cap p (Part.trans subY sy) rr))
end
end PathWeaverFormal.Roth.Restart
