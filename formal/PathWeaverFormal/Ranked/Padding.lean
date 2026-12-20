import PathWeaverFormal.Ranked.Weight

/-!
A random completion simultaneously leaves room for each possible
answer on the other side. Collisions with reserved positions, and
repeats within the completion, are counted separately.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

def collision (C w : List α) := ¬(w.Nodup ∧ separate w C)

theorem collision_count (C : List (Fin n)) (l : Nat) :
    n*cnt (words (ind n) l) (collision C) ≤ l*(l+C.length)*n^l := by
  induction l with
  | zero =>
    simp only [words,cnt_cons,collision,List.nodup_nil,separate,List.not_mem_nil,
      false_implies,implies_true,and_self,not_true_eq_false,ite_false]
    simp [cnt]
  | succ l ih =>
    let X := words (ind n) l
    have aux (w : List (Fin n)) (hw : w∈X) :
        cnt (ind n) (fun a => collision C (a::w)) ≤
        (l+C.length) + if collision C w then n else 0 := by
      by_cases c : collision C w
      · rw [ite_eq_left c]
        exact Nat.le_trans (cnt_le ..) (by rw [ind_len];omega)
      rw [ite_eq_right c,Nat.add_zero]
      let bad := pick (ind n) (fun a => collision C (a::w))
      have sub : bad ⊆ w++C := by
        intro a ha
        have q := (picked.mp ha).2
        simp only [collision,List.nodup_cons,separate,List.mem_cons,List.mem_append] at *
        grind
      have h := List.Nodup.length_le_of_subset (nodup_pick _ (List.nodup_finRange n)) sub
      rw [List.length_append,(word_mem.mp hw).1] at h
      exact h
    rw [word_count,count_swap]
    have z := sum_on _ _ _ aux
    have h (w : List (Fin n)) :
        (if collision C w then n else 0)=n*(if collision C w then 1 else 0) := by split <;>simp
    simp only [h] at z
    rw [total_add,total_const,total_mul,←indicator] at z
    unfold X at *
    rw [word_len,ind_len] at z
    apply Nat.le_trans (Nat.mul_le_mul_left n z)
    rw [Nat.mul_add,Nat.pow_succ']
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left n ih) _)
    apply Nat.le_trans (m:=((l+1)*(l+C.length))*(n*n^l))
    · exact Nat.le_of_eq (by rw [Nat.succ_mul,Nat.add_mul];ac_rfl)
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem fill {F : β → List (Row n)} {Q : β → List (Fin n)} {H : Nat}
    (C : List (Fin n)) (pool : List β) (use : β → Prop)
    (pn : 0<n) (pw : 0<W) (pk : 0<K) (sz : l≤s) (sl : 2*s≤W)
    (rate : H^2 * (4*s) * 16 ≤ n) (enough : 2*(2*W*K)*W^2 ≤ H)
    (short : 4*l*(l+C.length) ≤ n) (num : 4*pool.length ≤ K^t)
    (nd : ∀ v, (F v).Nodup)
    (st : ∀ v∈pool, use v → stable (F v) (Q v) s t) :
    ∃ w ∈ words (ind n) l, w.Nodup ∧ separate w C ∧
      ∀ v∈pool, use v → separate w (Q v) → ∃ x∈F v, off x w := by
  let X := words (ind n) l
  let R (v : β) (w : List (Fin n)) := use v ∧ failed (F v) (Q v) w
  have len : X.length=n^l := by rw [show X=words (ind n) l from rfl,word_len,ind_len]
  have pos : 0<X.length := by rw [len];exact Nat.pow_pos pn
  have a : 4*cnt X (collision C) ≤ X.length := by
    apply Nat.le_of_mul_le_mul_left _ pn
    rw [Nat.mul_left_comm,len]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (collision_count _ _))
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ short
  have b : 4*cnt X (fun w => ∃ v∈pool, R v w) ≤ X.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pk (n:=t))
    have u := cnt_union X pool R (a:=K^t) (b:=X.length) (by
      intro v hv
      by_cases h : use v
      · rw [len]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (cnt_mono (fun _ _ hp => hp.2)))
          (avoidance pn pw pk sz sl rate enough (nd v) (st v hv h))
      · simp [R,h,cnt_const])
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ num
  apply Classical.byContradiction
  intro no
  have d := cnt_or X (collision C) (fun w => ∃ v∈pool, R v w)
  have every (w : List (Fin n)) (hw : w∈X) :
      collision C w ∨ ∃ v∈pool, R v w := by
    apply Classical.byContradiction
    intro e
    have u : w.Nodup ∧ separate w C := Classical.byContradiction (fun h => e (Or.inl h))
    refine no ⟨w,hw,u.1,u.2,?_⟩
    intro v hv z s
    apply Classical.byContradiction
    intro h
    exact e (Or.inr ⟨v,hv,z,s,fun x hx f => h ⟨x,hx,f⟩⟩)
  rw [cnt_yes _ every] at d
  omega

end PathWeaverFormal.Ranked
