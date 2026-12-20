import PathWeaverFormal.Alternating.Checks.Family

/-! A fall in the number of marked blocks exposes many contradictory local tests. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches IsolatedSamples

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {f : Fin t → Fin J → Fin (m*2)}
    {P : Fin m → Prop} {S : Fin (m*2+t) → Prop}

def front (S : Fin (m*2+t) → Prop) (i : Fin (m*2)) := S (Fin.castAdd t i)
def back (S : Fin (m*2+t) → Prop) (i : Fin t) := S (Fin.natAdd (m*2) i)

def lost (P : Fin m → Prop) (S : Fin (m*2+t) → Prop) (i : Fin m) :=
  P i ∧ ¬∃ j, front S (join i j)
def missing (S : Fin (m*2+t) → Prop) (f : Fin t → Fin J → Fin (m*2)) (i : Fin t) :=
  Isolated (front S) (front S) (f i) ∧ ¬back S i

theorem small_front (S : Fin (m*2+t) → Prop) : count (front S)≤count S :=
  cnt_inject (List.nodup_finRange _) (Fin.castAdd t)
    (fun _ _ h => Fin.ext (congrArg (@Fin.val (m*2+t)) h)) (fun _ _ h => ⟨by simp,h⟩)

theorem small_back (S : Fin (m*2+t) → Prop) : count (back S)≤count S :=
  cnt_inject (List.nodup_finRange _) (Fin.natAdd (m*2))
    (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (m*2+t)) h))) (fun _ _ h => ⟨by simp,h⟩)

theorem children (P : Fin m → Prop) (S : Fin (m*2+t) → Prop) :
    count P≤count (lost P S)+count (front S) := by
  let hit i := ∃ j, front S (join i j)
  let h (i) : Fin 2 := if p : hit i then choose p else 0
  have z : count hit≤count (front S) := by
    apply cnt_inject (List.nodup_finRange _) (fun i => join i (h i))
      (fun _ _ e => (join_inj e).1)
    intro i _ p
    refine ⟨by simp,?_⟩
    rw [show h i=choose p from dite_eq_left _]
    exact choose_spec p
  apply Nat.le_trans _ (Nat.add_le_add_left z _)
  apply Nat.le_trans _ (cnt_or ..)
  exact cnt_mono (fun i _ q => by by_cases r : hit i;exact Or.inr r;exact Or.inl ⟨q,r⟩)

theorem drop (iso : Isolates f) (mt : t≤m*2)
    (parent : Dense (16*J) P) (child : ¬Dense (16*J) S) :
    Dense (32*J) (lost P S) ∨ Dense (32*J) (missing S f) := by
  by_cases a : Dense (32*J) (lost P S)
  · exact Or.inl a
  right
  change m≤16*J*count P at parent
  change ¬m*2+t≤16*J*count S at child
  change ¬m≤32*J*count (lost P S) at a
  have c := Nat.mul_le_mul_left J (children P S)
  rw [Nat.mul_add] at c
  have b := Nat.mul_le_mul_left J (small_front S)
  rw [Nat.mul_assoc] at parent child a
  have z := iso (front S) (by rw [Nat.mul_assoc 64];omega) (by rw [Nat.mul_assoc 2];omega)
  have u : successes f (Isolated (front S) (front S)) ≤ count (missing S f)+count (back S) := by
    apply Nat.le_trans _ (cnt_or ..)
    exact cnt_mono (fun i _ h => by by_cases e : back S i;exact Or.inr e;exact Or.inl ⟨h,e⟩)
  have v := Nat.mul_le_mul_left J (Nat.le_trans u (Nat.add_le_add_left (small_back S) _))
  rw [Nat.mul_add] at v
  rw [Nat.mul_assoc 2] at z
  change t≤32*J*count (missing S f)
  rw [Nat.mul_assoc];omega

theorem widen {A B : Fin m → Prop} (h : Dense g A) (le : ∀ i, A i → B i) : Dense g B :=
  Nat.le_trans h (Nat.mul_le_mul_left g (cnt_mono (fun i _ => le i)))

theorem lift_left (h : Dense g P) : Dense g (fun i : Fin (m*t) => P (unpair i).1) := by
  have z := whole P (fun _ _ => True) h (fun _ => all_dense t (by decide : 0<1))
  rw [Nat.mul_one] at z
  exact widen z (fun _ w => w.1)

theorem lift_right (h : Dense g P) : Dense g (fun i : Fin (t*m) => P (unpair i).2) := by
  have z := whole _ (fun _ => P) (all_dense t (by decide : 0<1)) (fun _ => h)
  rw [Nat.one_mul] at z
  exact widen z (fun _ w => w.2)

theorem offers_drop (iso : Isolates f) (mt : t≤m*2) (pj : 0<J) (P : Fin m → Prop)
    (S : Fin (m*2+t) → Prop) :
    Dense (32*J) (fun i : Fin (m*t) => Dense (16*J) P → ¬Dense (16*J) S →
      lost P S (unpair i).1 ∨ missing S f (unpair i).2) := by
  by_cases a : Dense (16*J) P ∧ ¬Dense (16*J) S
  · rcases drop iso mt a.1 a.2 with h|h
    · exact widen (lift_left h) (fun _ u _ _ => Or.inl u)
    · exact widen (lift_right h) (fun _ u _ _ => Or.inr u)
  · exact widen (all_dense _ (by omega : 0<32*J)) (fun _ _ b c => False.elim (a ⟨b,c⟩))

end
end Checks
end PathWeaverFormal.Alternating
