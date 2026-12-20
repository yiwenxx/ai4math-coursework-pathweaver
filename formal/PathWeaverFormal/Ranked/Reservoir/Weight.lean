import PathWeaverFormal.Ranked.Reservoir.Samples

/-!
Keep one entry for each feasible label, with weight two for each
query position still outside the forced right set. Thus forbidding
a popular group of positions at least halves each affected weight.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {F : List α → List α} {P Q w H U : List α} {V : List (List α)}

variable {D : List (List α)} {P' Q' X v : List α}

def weight (F : List α → List α) (s : Nat) (P Q v : List α) : Nat :=
  if Realizes F s P Q v then 2^(trim Q v).length else 0

def pool (D : List (List α)) (F : List α → List α) (s : Nat) (P Q : List α) :=
  D.flatMap fun v => List.replicate (weight F s P Q v) v

theorem pool_in : v∈pool D F s P Q ↔ v∈D ∧ Realizes F s P Q v := by
  rw [pool,List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,a⟩
    obtain ⟨pos,rfl⟩ := List.mem_replicate.mp a
    exact ⟨hu,Classical.byContradiction (fun no => pos (by simp [weight,no]))⟩
  · rintro ⟨hv,ok⟩
    exact ⟨v,hv,List.mem_replicate.mpr ⟨by simp [weight,ok],rfl⟩⟩

theorem pool_len (D : List (List α)) (F : List α → List α) (s : Nat) (P Q : List α) :
    (pool D F s P Q).length=total D (weight F s P Q) := by
  simp [pool,List.length_flatMap,total]

theorem pool_count (D : List (List α)) (F : List α → List α) (s : Nat) (P Q : List α)
    (E : List α → Prop) :
    cnt (pool D F s P Q) E = total D (fun v => if E v then weight F s P Q v else 0) := by
  induction D with
  | nil => simp [pool,cnt,total]
  | cons v D ih =>
    unfold pool at *
    rw [List.flatMap_cons,cnt_append,ih,total_cons]
    generalize weight F s P Q v = a
    congr 1
    induction a with
    | zero => simp [cnt]
    | succ a i =>
      rw [List.replicate_succ,cnt_cons,i]
      split <;>simp

theorem pool_top (h : ∀ v∈D, v.length≤L) :
    (pool D F s P Q).length≤D.length*2^L := by
  rw [pool_len,←total_const]
  apply sum_on
  intro v hv
  rw [weight]
  split
  · exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (trim_len ..) (h v hv))
  exact Nat.zero_le _

theorem relax (a : P⊆P') (b : Q⊆Q') (ok : Realizes F s P' Q' v) :
    Realizes F s P Q v := by
  obtain ⟨X,nd,e,p,q,r,u⟩ := ok
  exact ⟨X,nd,e,List.Subset.trans a p,fun i hi h => q i hi (b h),r,u⟩

theorem weight_mono (a : P⊆P') (b : Q⊆Q') :
    weight F s P' Q' v≤weight F s P Q v := by
  by_cases h : Realizes F s P' Q' v
  · rw [weight,weight,ite_eq_left h,ite_eq_left (relax a b h)]
    apply Nat.pow_le_pow_right (by decide)
    rw [trim,trim,length_pick,length_pick]
    exact cnt_mono (fun _ _ p i => p (b i))
  simp [weight,h]

theorem trim_drop (a : separate X Q) (b : separate v P) (hit : meets X v) :
    (trim (Q++trim P X) v).length+1 ≤ (trim Q v).length := by
  obtain ⟨i,iv,ix⟩ := hit
  generalize he : trim P X=T
  have it : i∈T := he ▸ trim_in.mpr ⟨ix,b i iv⟩
  have u : cnt v (· ∉ Q) =
      cnt v (· ∉ Q++T)+cnt v (fun y => y∉Q ∧ y∈T) := by
    apply cnt_pieces <;> simp only [List.mem_append] <;> grind
  rw [trim,trim,length_pick,length_pick,u]
  exact Nat.add_le_add_left (cnt_nonzero iv ⟨a i ix,it⟩) _

theorem strong_drop (a : P⊆P') (b : Q⊆Q') :
    (pool D F s P' Q').length+cnt (pool D F s P Q) (fun v => ¬Realizes F s P' Q' v) ≤
      (pool D F s P Q).length := by
  rw [pool_len,pool_count,pool_len,←total_add]
  apply sum_on
  intro v _
  by_cases h : Realizes F s P' Q' v
  · simpa only [h,not_true_eq_false,ite_false,Nat.add_zero] using
      (weight_mono (v:=v) (F:=F) (s:=s) a b)
  · simp [weight,h]

theorem weak_drop (a : separate X Q) :
    2*(pool D F s P (Q++trim P X)).length+cnt (pool D F s P Q) (meets X) ≤
      2*(pool D F s P Q).length := by
  rw [pool_len,pool_count,pool_len,←total_mul,←total_mul,←total_add]
  apply sum_on
  intro v _
  have m : weight F s P (Q++trim P X) v≤weight F s P Q v :=
    weight_mono (List.Subset.refl _) (fun _ h => List.mem_append_left _ h)
  by_cases hit : meets X v
  · rw [ite_eq_left hit]
    by_cases h : Realizes F s P (Q++trim P X) v
    · have old := relax (List.Subset.refl _) (Q:=Q) (fun _ h => List.mem_append_left _ h) h
      obtain ⟨Y,_,_,p,_,_,y⟩ := old
      have b : separate v P := fun i hi e => y i (p e) hi
      rw [weight,ite_eq_left h]
      have u := Nat.pow_le_pow_right (by decide : 0<2) (trim_drop a b hit)
      rw [Nat.pow_succ'] at u
      have e : weight F s P Q v = 2^(trim Q v).length := by
        rw [weight,ite_eq_left (relax (List.Subset.refl _) (fun _ h => List.mem_append_left _ h) h)]
      omega
    · rw [weight,ite_eq_right h];omega
  · rw [ite_eq_right hit];omega

end
end PathWeaverFormal.Ranked.Reservoir
