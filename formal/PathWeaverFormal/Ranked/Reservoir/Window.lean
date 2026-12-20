import PathWeaverFormal.Ranked.Reservoir.Stabilize

/-!
Embed a live window of n positions into a prefix of width b.
The positions after the window and before b belong to both inputs.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {m b : Nat} {X Z : List (Fin n)}

def mask (m b : Nat) (Z : List (Fin n)) : Input m :=
  fun i => i.val<b ∧ ∀ j∈Z, j.val≠i.val

def put (m b : Nat) (X : List (Fin n)) := mask m b (trim X (ind n))

theorem put_iff {i : Fin m} : put m b X i ↔
    i.val<b ∧ ∀ j : Fin n, j.val=i.val → j∈X := by
  simp only [put,mask,trim_in,ind,List.mem_finRange,true_and]
  grind

theorem mask_count (small : n≤b) (wide : b≤m) (nd : Z.Nodup) :
    count (mask m b Z)+Z.length=b := by
  let I : Input m := fun i => i.val<b
  have len : count I=b := by
    have e : I=extend m (n:=b) (fun _ => True) := by
      funext i
      apply propext
      exact ⟨fun h => ⟨⟨i.val,h⟩,rfl,trivial⟩,fun ⟨j,e,_⟩ => by unfold I;omega⟩
    rw [e,extend_count wide,count,cnt_const,ite_true,List.length_finRange]
  let E := extend m (n:=n) (fun j => j∈Z)
  have u : count E=Z.length := by
    rw [show E=extend m (n:=n) (fun j => j∈Z) from rfl,
      extend_count (Nat.le_trans small wide),count_list nd]
  rw [←u]
  apply Eq.trans _ len
  symm
  apply cnt_pieces
  · intro i
    unfold I E extend mask
    constructor
    · intro h
      by_cases a : ∃ j : Fin n, j.val=i.val ∧ j∈Z
      · exact Or.inr a
      exact Or.inl ⟨h,fun j hj e => a ⟨j,e,hj⟩⟩
    · rintro (⟨a,_⟩|⟨j,e,_⟩)
      · exact a
      · omega
  · rintro i ⟨_,h⟩ ⟨j,e,hj⟩
    exact h j hj e

theorem put_count (small : n≤b) (wide : b≤m) (nd : X.Nodup) :
    count (put m b X)+n=b+X.length := by
  have u := mask_count small wide (Z:=trim X (ind n)) (nodup_pick _ (List.nodup_finRange _))
  have v : (trim X (ind n)).length+X.length=n := by
    rw [trim,length_pick,←count_list nd]
    exact (cnt_neg ..).trans List.length_finRange
  unfold put
  omega

theorem across (F G : Input m → Fin L → Fin m) (sep : separate X Z)
    (left : response X (F (put m b X))⊆Z)
    (right : response Z (G (mask m b Z))⊆X) :
    (∀ i, put m b X i → mask m b Z i) ∧ missBoth F G (put m b X) (mask m b Z) := by
  refine ⟨fun i hi => ⟨(put_iff.mp hi).1,fun j hj e =>
    sep j ((put_iff.mp hi).2 j e) hj⟩,?_,?_⟩
  · rintro i ⟨h,q⟩
    refine put_iff.mpr ⟨h,?_⟩
    intro j e
    exact Classical.byContradiction (fun a => q j (left (response_mem.mpr ⟨a,i,e⟩)) e)
  · rintro i ⟨h,q⟩
    refine put_iff.mpr ⟨h,?_⟩
    intro j e
    exact right (response_mem.mpr ⟨fun u => q j u e,i,e⟩)

theorem obstruction_at (F G : Input m → Fin L → Fin m)
    (h : Budget s k L d z) (small : n≤b) (wide : b≤m) (room : s+z≤n)
    (space : s+16*z*s≤n) (labels : (n+1)^L*2^L≤2^d) (tests : 4*(n+1)^L≤2^d) :
    ∃ X Y : Input m, count X+n=b+s ∧ count Y+z=b ∧ (∀ i, X i → Y i) ∧ missBoth F G X Y := by
  let f (X : List (Fin n)) := response X (F (put m b X))
  have a : Instance (ind n) f (palette n L) s L d z := by
    refine ⟨fun _ => List.mem_finRange _,List.nodup_finRange _,by rw [ind_len];exact room,
      by rw [palette_size];exact labels,fun _ hv => palette_len hv,?_⟩
    intro X _ _
    exact ⟨responsive _ _,fun _ hi hv => (response_mem.mp hv).1 hi⟩
  obtain ⟨Z,nz,ez,r⟩ := right_row a h (by rw [ind_len];exact space) (palette n L)
    (fun _ hv => palette_len hv) (by rw [palette_size];exact tests)
  let w := response Z (G (mask m b Z))
  obtain ⟨X,nx,ex,sub,sep,l⟩ := r w (responsive ..) (fun _ hv => (response_mem.mp hv).1)
  refine ⟨put m b X,mask m b Z,?_,?_,across F G sep l sub⟩
  · rw [put_count small wide nx,ex]
  · rw [←ez,mask_count small wide nz]

end
end PathWeaverFormal.Ranked.Reservoir
