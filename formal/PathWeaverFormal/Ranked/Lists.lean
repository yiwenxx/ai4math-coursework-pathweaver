import PathWeaverFormal.Ranked.Budget

/-!
Pass between the initial segment of size n and the full universe of
size m. Blanks are allowed when coding the list of relevant queries.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

open UniversalSelector
variable {m L : Nat}

def extend (m : Nat) (X : Input n) : Input m := fun i => ∃ j : Fin n, j.val=i.val ∧ X j

theorem count_list {u : List (Fin n)} (nd : u.Nodup) :
    count (fun i => i∈u)=u.length := by
  let D := pick (ind n) (fun i => i∈u)
  have e (i : Fin n) : i∈D ↔ i∈u := by simp [D,picked,ind]
  exact Nat.le_antisymm (List.Nodup.length_le_of_subset (nodup_pick _ (List.nodup_finRange _))
    (fun i h => (e i).mp h)) (List.Nodup.length_le_of_subset nd (fun i h => (e i).mpr h))

theorem extend_count (h : n≤m) (X : Input n) : count (extend m X)=count X := by
  let u := (pick (ind n) X).map (Fin.castLE h)
  have nd : u.Nodup := map_nodup (nodup_pick _ (List.nodup_finRange n))
    (fun x _ y _ e => Fin.ext (congrArg (@Fin.val m) e))
  have a : extend m X=(fun i => i∈u) := by
    funext i
    apply propext
    simp only [extend,u,List.mem_map,picked]
    constructor
    · rintro ⟨j,e,hj⟩
      exact ⟨j,⟨List.mem_finRange j,hj⟩,Fin.ext e⟩
    · rintro ⟨j,⟨_,hj⟩,e⟩
      exact ⟨j,congrArg Fin.val e,hj⟩
  rw [a,count_list nd,List.length_map];rfl

def lowerInput (m : Nat) (x : Row n) := extend m (fun i => x i=true)
def upperInput (m : Nat) (b : List (Fin n)) := extend m (fun i => i∉b)

theorem upper_count (h : n≤m) (b : List (Fin n)) (nd : b.Nodup) :
    count (upperInput m b)+b.length=n := by
  rw [upperInput,extend_count h,←count_list nd]
  exact (cnt_neg _ _).trans (List.length_finRange)

def symbol (b : List (Fin n)) (i : Fin m) : Option (Fin n) :=
  if e : i.val<n then
    let j := i.castLT e
    if j∈b then none else some j
  else none

def response (b : List (Fin n)) (v : Fin L → Fin m) :=
  (List.ofFn (fun i => symbol b (v i))).filterMap id

theorem response_mem {b : List (Fin n)} {v : Fin L → Fin m} {j : Fin n} :
    j∈response b v ↔ j∉b ∧ ∃ i, j.val=(v i).val := by
  rw [response,List.mem_filterMap]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp only [id,symbol] at e
    split at e
    · split at e
      · contradiction
      · rename_i p
        cases e
        exact ⟨p,i,rfl⟩
    · contradiction
  · rintro ⟨hj,i,e⟩
    refine ⟨symbol b (v i),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    have l : (v i).val<n := by omega
    have u : (v i).castLT l=j := Fin.ext e.symm
    simp [symbol,l,u,hj]

def palette (n L : Nat) :=
  (samples (none :: (ind n).map some) L).map (fun v => (List.ofFn v).filterMap id)

theorem palette_size (n L : Nat) : (palette n L).length=(n+1)^L := by
  simp [palette,length_samples,ind_len]
theorem palette_len {b : List (Fin n)} (h : b∈palette n L) : b.length≤L := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_trans (List.length_filterMap_le ..) (by simp)

theorem responsive (b : List (Fin n)) (v : Fin L → Fin m) :
    response b v ∈ palette n L := by
  refine List.mem_map.mpr ⟨fun i => symbol b (v i),mem_samples.mpr (fun j => ?_),rfl⟩
  cases symbol b (v j) <;> simp [ind]

def missBoth (F G : Input m → Fin L → Fin m) (X Y : Input m) :=
  (∀ i, Y (F X i) → X (F X i)) ∧ (∀ j, Y (G Y j) → X (G Y j))

theorem collapse (F G : Input m → Fin L → Fin m) (z : Row n) (b : List (Fin n))
    (left : includes b z (response [] (F (lowerInput m z))))
    (right : ∀ i∈response b (G (upperInput m b)), z i=true) :
    missBoth F G (lowerInput m z) (upperInput m b) := by
  constructor
  · rintro i ⟨j,e,hj⟩
    exact ⟨j,e,(left j (response_mem.mpr ⟨by simp,i,e⟩)).resolve_left hj⟩
  · rintro i ⟨j,e,hj⟩
    exact ⟨j,e,right j (response_mem.mpr ⟨hj,i,e⟩)⟩

end PathWeaverFormal.Ranked
