import PathWeaverFormal.Alternating.Bundle

/-! Counting successful paths through a tree of local markers. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Spread

namespace Routes
variable {α β : Type} {m n d s g u U V w Q R t k B H D : Nat}

noncomputable def unpair (j : Fin (m*w)) := Classical.choose (pair_index j)

theorem unpair_join (i : Fin m) (j : Fin w) : unpair (join i j)=(i,j) := by
  obtain ⟨a,b⟩ := join_inj (Classical.choose_spec (pair_index (join i j)))
  exact Prod.ext a b

theorem whole {l : Nat} (S : Fin m → Prop) (T : Fin m → Fin w → Prop)
    (wide : Dense l S) (thick : ∀ i, Dense g (T i)) :
    Dense (l*g) (fun j : Fin (m*w) => S (unpair j).1 ∧ T (unpair j).1 (unpair j).2) := by
  let hits (is : List (Fin m)) (j : Fin (m*w)) :=
    (unpair j).1 ∈ is ∧ S (unpair j).1 ∧ T (unpair j).1 (unpair j).2
  let js := List.finRange (m*w)
  have le (is : List (Fin m)) (nd : is.Nodup) :
      cnt is S*w≤g*cnt js (hits is) := by
    induction is with
    | nil => simp [cnt]
    | cons i is ih =>
      obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
      let head (j : Fin (m*w)) := (unpair j).1=i ∧ S i ∧ T i (unpair j).2
      have pieces : cnt js (hits (i::is))=cnt js (hits is)+cnt js head := by
        apply cnt_pieces
        · intro j
          unfold hits head
          by_cases h : (unpair j).1=i
          · simp [h,out]
          · simp [h]
        · intro j a b
          exact out (b.1 ▸ a.1)
      rw [cnt_cons,pieces,Nat.add_mul,Nat.mul_add]
      apply Nat.add_le_add (ih rest)
      split
      next h =>
        rw [Nat.one_mul]
        apply Nat.le_trans (thick i)
        apply Nat.mul_le_mul_left
        apply cnt_inject (List.nodup_finRange _) (join i) (fun x y eq => (join_inj eq).2)
        intro x _ hx
        exact ⟨by simp [js],by simp [head,unpair_join,h,hx]⟩
      next => simp
  unfold Dense at *
  apply Nat.le_trans (Nat.mul_le_mul_right w wide)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simpa only [hits,List.mem_finRange,true_and,js] using le (List.finRange m) (List.nodup_finRange _)

def accept (l : Nat) (S : Fin m → Prop) (i : Fin m) : Prop := Dense l S → S i

theorem dense_accept {l : Nat} (hl : 0<l) (S : Fin m → Prop) : Dense l (accept l S) := by
  by_cases h : Dense l S
  · rw [show accept l S=S from funext fun i => by simp [accept,h]]; exact h
  · rw [show accept l S=(fun _ => True) from funext fun i => by simp [accept,h]]; exact all_dense m hl

theorem joint (ys : List β) (P : Fin m → β → Prop)
    (le : ∀ i, Q*cnt ys (fun x => ¬P i x)≤R*ys.length) :
    Q*cnt ys (fun x => ¬∀ i, P i x)≤m*R*ys.length := by
  have h := cnt_union ys (List.finRange m) (fun i x => ¬P i x) (fun i _ => le i)
  rw [List.length_finRange,← Nat.mul_assoc] at h
  apply Nat.le_trans _ h
  apply Nat.mul_le_mul_left
  apply cnt_mono
  intro x _ no
  obtain ⟨i,hi⟩ := Classical.not_forall.mp no
  exact ⟨i,by simp,hi⟩

theorem both {R' : Nat} (ys : List β) (P S : β → Prop)
    (hp : Q*cnt ys (fun x => ¬P x)≤R*ys.length)
    (hs : Q*cnt ys (fun x => ¬S x)≤R'*ys.length) :
    Q*cnt ys (fun x => ¬(P x ∧ S x))≤(R+R')*ys.length := by
  rw [Nat.add_mul]
  apply Nat.le_trans _ (Nat.add_le_add hp hs)
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (cnt_or _ _ _)
  apply cnt_mono
  intro x _ h
  exact or_iff_not_imp_left.mpr (fun a b => h ⟨Classical.byContradiction a,b⟩)

end Routes
end PathWeaverFormal.Alternating

