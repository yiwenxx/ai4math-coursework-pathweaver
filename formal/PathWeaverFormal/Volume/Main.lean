import PathWeaverFormal.Volume.Select

/-!
The integer minimum-rank invariant. The normalization is A/L², with
per-vertex weights w/L. This is distinct from the continuous spectral
functional in the paper, which is not formalized in this core-only library.
-/
namespace PathWeaverFormal.Volume
open PairConflict Jsp158

def Feasible (N r : Nat) := ∃ L w A, Data N L w A ∧ RankLE N A r

theorem lift (N : Nat) : Feasible N (h N) := by
  obtain ⟨c,bd,ok⟩ := color_iff.mp (Nat.le_refl (h N))
  refine ⟨1,fun _ => 0,block c,of_legal ok,rank_of_rows bd ?_⟩
  intro i k j eq
  simp only [block,eq]

private theorem least (N : Nat) : ∃ r, Feasible N r ∧ ∀ s, Feasible N s → r≤s := by
  suffices ∀ n, Feasible N n → ∃ r, Feasible N r ∧ ∀ s, Feasible N s → r≤s from
    this _ (lift N)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ok
    by_cases lower : ∃ j, j<n ∧ Feasible N j
    · obtain ⟨j,lt,hj⟩ := lower
      exact ih j lt hj
    · exact ⟨n,ok,fun j hj => Nat.le_of_not_gt (fun lt => lower ⟨j,lt,hj⟩)⟩

noncomputable def minimum (N : Nat) := Classical.choose (least N)

theorem minimum_spec (N : Nat) :
    Feasible N (minimum N) ∧ ∀ s, Feasible N s → minimum N ≤ s :=
  Classical.choose_spec (least N)

theorem sandwich (N : Nat) : minimum N ≤ h N ∧ h N ≤ minimum N + 64 := by
  obtain ⟨⟨_,_,_,d,r⟩,best⟩ := minimum_spec N
  exact ⟨best _ (lift N),rounding d r⟩

theorem original {N : Nat} (large : 4≤N) :
    ∃ k, Forces N k ∧ (∀ j, Forces N j → j≤k) ∧ minimum N ≤ k+1 ∧ k ≤ minimum N+63 := by
  obtain ⟨yes,maximal⟩ := original_threshold large
  have b := sandwich N
  exact ⟨h N-1,yes,maximal,by omega,by omega⟩

#print axioms sandwich
#print axioms original
end PathWeaverFormal.Volume
