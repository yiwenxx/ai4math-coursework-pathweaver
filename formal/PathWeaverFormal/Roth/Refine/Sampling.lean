import PathWeaverFormal.Roth.Refine.Prices

/-! Successive common images from the rarest threshold down to the target. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster Shell Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b l j p v m u A E C D d k : Nat} {Y U V T Z W : Part n}
    {P : G n → G n → Prop}

variable [NeZero n]

theorem sampling_at {budget : Nat} (inv : Invariant P) (cost : (l+1)*unitCost b j≤budget) (enough : accuracy l j+3≤v) (hv : reserved l≤v) (le : D≤lastBudget b)
    (pay : Joint.floor l*(spaceFor l j*v)≤D)
    (layers : ∀ p, p≤l → Cluster.Layers Y.xs U.xs P (weight l j p) (band v p))
    (hit : 2^(2*v)*total Y.xs (fun x => cnt Y.xs (fun y => ¬P x y))≤Y.xs.length*Y.xs.length)
    (uw : U.xs.length≤2*W.xs.length) (ly : Loss W Y D)
    (plus : ∀ y ∈ Y, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ Y, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z, Z ⊆ T ∧ Loss T Z budget ∧
      Shared Y U T Z P v (2^accuracy l j) (sample l j 0) := by
  have hv' := enough
  have pv := Nat.lt_of_lt_of_le (reserve_pos l) hv
  have step (p) (cut : p≤l) {Z : Part n} (sub : Z ⊆ T)
      (pool : List (G n)) {E : Nat} (size : pool.length≤2^E*Y.xs.length)
      (close : ∀ z ∈ Z, 4*sample l j p*cnt Y.xs (fun y => y+z ∉ pool)≤Y.xs.length) :
      ∃ I, I ⊆ T ∧ Loss Z I (2+E*sample l j p) ∧
        Shared Y U T I P (band v p) (2^accuracy l j) (sample l j p) := by
    obtain ⟨pm,hk,pu,few,en⟩ := samples_pay hv' p
    exact reduce inv pm (layers p cut) few (Nat.le_refl _) hk pu en hit sub pool size close
  suffices ∀ i p, i+p=l → ∃ Z, Z ⊆ T ∧ Loss T Z ((i+1)*unitCost b j) ∧
      Shared Y U T Z P (band v p) (2^accuracy l j) (sample l j p) by
    obtain ⟨Z,sub,loss,h⟩ := this l 0 rfl
    rw [band_zero] at h
    exact ⟨Z,sub,loss.more cost,h⟩
  intro i
  induction i with
  | zero =>
    intro p ep
    have eq : p=l := by omega
    subst p
    have size : U.xs.length≤2^(D+1)*Y.xs.length := by
      rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.le_trans uw (Nat.mul_le_mul_left 2 ly)
    have close (z) (hz : z ∈ T) :
        4*sample l j l*cnt Y.xs (fun y => y+z ∉ U.xs)≤Y.xs.length := by
      rw [cnt_congr _ (Q:=fun _ => False) (fun y hy => iff_false_intro
        (fun no => no (plus y hy z hz))),cnt_const]
      simp
    obtain ⟨Z,sub,loss,h⟩ := step l (Nat.le_refl _) (Part.self T) U.xs size close
    rw [Nat.one_mul]
    exact ⟨Z,sub,loss.more (first_cost le),h⟩
  | succ i ih =>
    intro p ep
    obtain ⟨Z,sub,loss,h⟩ := ih (p+1) (by omega)
    have cut : p+1≤l := by omega
    obtain ⟨pool,size,small⟩ := next_pool h (Nat.two_pow_pos _) (layers _ cut) sub diff
    have close (z) (hz : z ∈ Z) :
        4*sample l j p*cnt Y.xs (fun y => y+z ∉ pool)≤Y.xs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ (for_pool (by omega))) (small z hz)
    obtain ⟨I,subI,li,s⟩ := step p (by omega) sub pool size close
    rw [Nat.succ_mul]
    exact ⟨I,subI,loss.trans (li.more (more_cost pv cut le pay)),s⟩

theorem sampling (inv : Invariant P) (hl : l≤fineMesh b) (pl : l=0 ∨ l=fineMesh b)
    (hj : j≤b) (hv : reserved l≤v) (le : D≤lastBudget b)
    (pay : Joint.floor l*(spaceFor l j*v)≤D)
    (layers : ∀ p, p≤l → Cluster.Layers Y.xs U.xs P (weight l j p) (band v p))
    (hit : 2^(2*v)*total Y.xs (fun x => cnt Y.xs (fun y => ¬P x y))≤Y.xs.length*Y.xs.length)
    (uw : U.xs.length≤2*W.xs.length) (ly : Loss W Y D)
    (plus : ∀ y ∈ Y, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ Y, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z, Z ⊆ T ∧ Loss T Z (payment b j) ∧
      Shared Y U T Z P v (2^accuracy l j) (sample l j 0) := by
  exact sampling_at inv (payment_le hl) (moderate pl hj hv) hv le pay layers hit uw ly plus diff

end
end PathWeaverFormal.Roth.Restart.Refine
