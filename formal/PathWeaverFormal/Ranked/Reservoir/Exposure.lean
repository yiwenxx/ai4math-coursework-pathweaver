import PathWeaverFormal.Ranked.Reservoir.Witness

/-!
Successive exposure of at most two entries per failed witness.
The two sample sizes may decrease at different rates.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {F : List α → List α} {P Q w H U : List α} {V : List (List α)}

private theorem rare_pad (nd : U.Nodup) (rate : 8*r*s≤U.length) (X : List α) (size : X.length=s) :
    8*r*cnt U (· ∈ X)≤U.length := by
  have a := List.Nodup.length_le_of_subset (nodup_pick (· ∈ X) nd)
    (l₂:=X) (fun _ h => (picked.mp h).2)
  rw [length_pick,size] at a
  exact Nat.le_trans (Nat.mul_le_mul_left _ a) rate

theorem decay (ok : Ready F s k L P Q V) (nd : U.Nodup) (rate : 8*r*s≤U.length)
    (small : w.length≤L) (sep : separate w Q)
    (len : 2*t≤l) (top : l≤k) (space : H.length+2*t*(L+1)≤k*(L+1)) :
    2^t*mass (words V l) (words U r) (blocked F s P Q w H) ≤ V.length^l*U.length^r := by
  induction t generalizing l r H with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans (mass_top ..) (by simp only [word_len];exact Nat.le_refl _)
  | succ t ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [show 2*(t+1)=2*t+2 by omega,Nat.add_mul,Nat.two_mul (L+1)] at space
      rw [Nat.pow_succ',mass_head,Nat.pow_succ',Nat.mul_assoc V.length]
      apply charge V (fun v => ¬deep F s P Q w H v) _
        (ok.rich w H small sep (by omega))
      · intro v hv
        have vl := ok.short v hv
        have a := ih (H:=H++v) (l:=l) rate (by omega) (by omega)
          (by rw [List.length_append];omega)
        apply Nat.le_trans _ a
        apply Nat.mul_le_mul_left
        apply sum_on
        exact fun _ _ => cnt_mono (fun _ _ h => release h)
      · intro v hv good
        have vl := ok.short v hv
        obtain ⟨X,hX⟩ := Classical.byContradiction good
        have size := hX.2.1
        have xq : separate X Q := fun i hi h => hX.2.2.2.1 i hi (List.mem_append_left _ h)
        have a : 8*l*cnt V (meets X)≤V.length :=
          Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : l≤k)))
            (ok.sparse X (by omega) xq)
        apply combine V U (meets X) (· ∈ X) _
          (fun _ _ _ _ a b => blocked_eq (fun x => by simp only [List.mem_cons,a]) b)
          (fun _ _ _ _ h => obstruction h hX) a (rare_pad nd rate X size)
        · intro u hu _
          have ul := ok.short u hu
          have b := ih (H:=H++v++u) (l:=l-1) rate (by omega) (by omega)
            (by simp only [List.length_append];omega)
          apply Nat.le_trans _ b
          apply Nat.mul_le_mul_left
          apply sum_on
          exact fun _ _ => cnt_mono (fun _ _ h => release (release h))
        · intro y _ _
          have rate' : 8*(r-1)*s≤U.length :=
            Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              (Nat.sub_le _ _))) rate
          have b := ih (H:=y::(H++v)) (l:=l) rate' (by omega) (by omega)
            (by rw [List.length_cons,List.length_append];omega)
          apply Nat.le_trans _ b
          apply Nat.mul_le_mul_left
          apply sum_on
          exact fun _ _ => cnt_mono (fun _ _ h => drop_pad (release h))

theorem mass_union {γ : Type} (xs : List α) (ys : List β) (tests : List γ)
    (R : γ → α → β → Prop)
    (h : ∀ w∈tests, K*mass xs ys (R w)≤B) :
    K*mass xs ys (fun x y => ∃ w∈tests, R w x y)≤tests.length*B := by
  rw [←total_const tests B]
  apply Nat.le_trans _ (sum_on tests _ _ h)
  rw [total_mul]
  apply Nat.mul_le_mul_left
  unfold mass
  rw [sum_swap tests xs (fun w x => cnt ys (R w x))]
  apply sum_on
  intro x _
  rw [count_swap tests ys (fun w y => R w x y),indicator]
  apply sum_on
  intro y _
  split
  · rename_i e
    obtain ⟨w,u,v⟩ := e
    exact cnt_nonzero u v
  · exact Nat.zero_le _

end
end PathWeaverFormal.Ranked.Reservoir
