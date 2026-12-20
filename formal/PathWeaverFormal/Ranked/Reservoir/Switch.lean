import PathWeaverFormal.Ranked.Reservoir.Stabilize

/-!
Counting by independently interchanging the entries of each pair.
The input list may contain repetitions. The estimate is obtained
by summing over the two orders, so no choice of indexing is needed.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

inductive Cross : List α → List α → List α → List α → Prop where
  | nil : Cross [] [] [] []
  | keep {A B C D : List α} {x y} : Cross A B C D →
      Cross (x::A) (y::B) (x::C) (y::D)
  | flip {A B C D : List α} {x y} : Cross A B C D →
      Cross (x::A) (y::B) (y::C) (x::D)

theorem Cross.members {A B C D : List α} (c : Cross A B C D) (v : α) :
    v∈A++B ↔ v∈C++D := by
  induction c with
  | nil => rfl
  | keep _ ih | flip _ ih =>
    simp only [List.mem_append,List.mem_cons] at *
    grind

theorem Cross.refl {A B : List α} (h : A.length=B.length) : Cross A B A B := by
  induction A generalizing B with
  | nil => cases B <;> simp_all [Cross.nil]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      exact Cross.keep (ih (by simpa using h))

def Unique (E : List α → List α → Prop) :=
  ∀ {A B C D}, Cross A B C D → E A B → E C D → A=C ∧ B=D ∧
    ∀ x, x∈A → x∉B

def sides (E : List α → List α → Prop) (x y : α) (A B : List α) :=
  E (x::A) (y::B) ∨ E (y::A) (x::B)

theorem Unique.sides {E : List α → List α → Prop} (e : Unique E) (x y : α) :
    Unique (Pairs.sides E x y) := by
  intro A B C D c a b
  have eq {a b h j : α} (r : E (a::A) (b::B)) (t : E (h::C) (j::D))
      (u : Cross (a::A) (b::B) (h::C) (j::D)) : A=C ∧ B=D ∧ ∀ v, v∈A → v∉B := by
    obtain ⟨x,y,z⟩ := e u r t
    exact ⟨(List.cons.inj x).2,(List.cons.inj y).2,
      fun v hv i => z _ (List.mem_cons_of_mem _ hv) (List.mem_cons_of_mem _ i)⟩
  rcases a with a|a <;> rcases b with b|b
  · exact eq a b (Cross.keep c)
  · exact eq a b (Cross.flip c)
  · exact eq a b (Cross.flip c)
  · exact eq a b (Cross.keep c)

theorem sides_mass (U : List (List α)) {E : List α → List α → Prop}
    (e : Unique E) (x y : α) (sz : ∀ A∈U, A.length=k) :
    mass U U (sides E x y) =
      mass U U (fun A B => E (x::A) (y::B)) +
      mass U U (fun A B => E (y::A) (x::B)) := by
  rw [mass,mass,mass,←total_add]
  apply sum_eq
  intro A hA
  simp only [indicator,←total_add]
  apply sum_eq
  intro B hB
  have d (a : E (x::A) (y::B)) (b : E (y::A) (x::B)) : False := by
    obtain ⟨u,_,v⟩ := e (Cross.flip (Cross.refl ((sz A hA).trans (sz B hB).symm))) a b
    exact v _ (List.mem_cons_self ..) (List.mem_cons.mpr (Or.inl (List.cons.inj u).1))
  unfold sides
  grind

theorem paired_mass (V : List α) (E : List α → List α → Prop) (k : Nat) :
    mass (words V (k+1)) (words V (k+1)) E =
      total V (fun x => total V (fun y =>
        mass (words V k) (words V k) (fun A B => E (x::A) (y::B)))) := by
  rw [mass_head]
  apply sum_eq
  intro x _
  rw [mass_swap,mass_head]
  apply sum_eq
  intro y _
  rw [mass_swap]

theorem capacity (V : List α) (k : Nat) {E : List α → List α → Prop} (e : Unique E) :
    2^k*mass (words V k) (words V k) E ≤ V.length^k*V.length^k := by
  induction k generalizing E with
  | zero => simpa only [word_len,Nat.pow_zero,Nat.one_mul] using
      mass_top (words V 0) (words V 0) E
  | succ k ih =>
    let U := words V k
    let f (x y : α) := mass U U (fun A B => E (x::A) (y::B))
    have cap : total V (fun x => total V (fun y => 2^k*(f x y+f y x))) ≤
        total V (fun _ => total V (fun _ => V.length^k*V.length^k)) := by
      apply sum_on
      intro x _
      apply sum_on
      intro y _
      have h := ih (e.sides x y)
      rw [sides_mass _ e x y (fun A ha => (word_mem.mp ha).1)] at h
      exact h
    simp only [total_mul,total_add,total_const] at cap
    rw [sum_swap V V (fun x y => f y x),←Nat.two_mul] at cap
    rw [paired_mass,Nat.pow_succ,Nat.pow_succ', Nat.mul_assoc]
    apply Nat.le_trans cap
    exact Nat.le_of_eq (by ac_rfl)

end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
