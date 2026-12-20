import PathWeaverFormal.Alternating.Batches.Compose

/-! Sample a dyadic number of paths. A single marked path has constant
probability for at least one of the lengths. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread IsolatedSamples

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

theorem one_hit (P : α → Prop) (xs : List α) (pos : 0<xs.length)
    (lo : xs.length≤4*n*cnt xs P) (hi : 2*n*cnt xs P≤xs.length) :
    (samples xs n).length ≤ 8*cnt (samples xs n) (Isolated P P) := by
  let U (x : α) := ¬P x
  let W := samples xs n
  have miss : W.length ≤ 2*cnt xs U^n := by
    let E (v : Fin n → α) := ∃ i, P (v i)
    have loss : 2*cnt W E ≤ W.length := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (any_bound xs P n))
      rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm W.length]
      exact Nat.mul_le_mul_right _ hi
    have c : cnt W (fun v => ¬E v)=cnt xs U^n := by
      rw [←cnt_all]
      apply cnt_congr
      simp [U,E]
    have := cnt_neg W E
    omega
  have a := isolation xs P P (fun _ h => h) n
  change cnt W _*cnt xs U=n*cnt xs P*cnt xs U^n at a
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ 2*cnt xs U^n*(4*n*cnt xs P) := Nat.mul_le_mul miss lo
    _ = 8*(cnt W (Isolated P P)*cnt xs U) := by rw [a,show 8=2*4 by decide];ac_rfl
    _ ≤ 8*(cnt W (Isolated P P)*xs.length) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cnt_le ..))
    _ = _ := (Nat.mul_assoc ..).symm

theorem find_exp {a : Nat} (e : w≤4*(2^h)*a) :
    ∃ j≤h, w≤4*2^j*a ∧ (j=0 ∨ 2*2^j*a≤w) := by
  induction h with
  | zero => exact ⟨_,Nat.le_refl _,e,Or.inl rfl⟩
  | succ h ih =>
    by_cases b : w≤4*2^h*a
    · obtain ⟨j,l,q⟩ := ih b
      exact ⟨j,by omega,q⟩
    refine ⟨h+1,Nat.le_refl _,e,Or.inr ?_⟩
    rw [Nat.pow_succ',←Nat.mul_assoc]
    exact Nat.le_of_lt (Nat.lt_of_not_ge b)

theorem dyadic {P : Fin w → Prop} (hw : 0<w) (hit : Dense (2^h) P) :
    ∃ j : Fin (h+1), w^(2^j.val) ≤
      8*cnt (samples (List.finRange w) (2^j.val)) (Isolated P P) := by
  let X := List.finRange w
  have cap : w≤4*2^h*cnt X P := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans hit (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨j,l,u,a⟩ := find_exp cap
  refine ⟨⟨j,by omega⟩,?_⟩
  change w^2^j ≤ 8*cnt (samples X (2^j)) _
  apply Nat.le_trans (Nat.le_of_eq (show w^2^j=(samples X (2^j)).length by
    rw [length_samples,show X.length=w from List.length_finRange]))
  rcases a with rfl|v
  · have b : cnt (samples X 1) (Isolated P P) = cnt X P := by
      have eq (v : Fin 1 → Fin w) : Isolated P P v ↔ ∀ i, P (v i) := by
        have uniq (i j : Fin 1) : i=j := Fin.ext (by omega)
        exact ⟨fun ⟨i,e,_⟩ j => (uniq i j) ▸ e,fun y => ⟨0,y _,fun j _ => uniq _ j⟩⟩
      rw [cnt_congr _ (fun x _ => eq x),cnt_all,Nat.pow_one]
    rw [Nat.pow_zero,b,length_samples,Nat.pow_one,show X.length=w from List.length_finRange]
    rw [Nat.pow_zero] at u
    omega
  exact one_hit _ _ (by simpa only [X,List.length_finRange] using hw)
    (by simpa only [X,List.length_finRange] using u)
    (by simpa only [X,List.length_finRange] using v)

end
end Batches
end PathWeaverFormal.Alternating
