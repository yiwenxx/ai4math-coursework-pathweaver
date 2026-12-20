import PathWeaverFormal.Roth.Part

/-! Arithmetic–geometric mean by combining two entries on opposite sides
of the target. This also works for lists with repeated entries. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {α : Type} {xs ys : List α} {f g : α → Real} {x y z : Real}

def pr (xs : List α) (f : α → Real) : Real :=
  xs.foldr (fun i p => f i*p) 1

namespace pr

@[simp] theorem nil (f : α → Real) : pr [] f=1 := rfl
theorem cons (i : α) (xs : List α) (f : α → Real) : pr (i::xs) f=f i*pr xs f := rfl

theorem append (xs ys : List α) (f : α → Real) :
    pr (xs++ys) f=pr xs f*pr ys f := by
  induction xs with
  | nil => rw [List.nil_append,nil,Semiring.one_mul]
  | cons i xs ih => rw [List.cons_append,cons,ih,cons,Semiring.mul_assoc]

theorem mul (xs : List α) (f g : α → Real) :
    pr xs (fun i => f i*g i)=pr xs f*pr xs g := by
  induction xs with
  | nil => rw [nil,nil,nil,Semiring.one_mul]
  | cons i xs ih => rw [cons,ih,cons,cons];grind only

theorem const (xs : List α) (x : Real) : pr xs (fun _ => x)=x^xs.length := by
  induction xs with
  | nil => rw [nil,List.length_nil,Semiring.pow_zero]
  | cons i xs ih => rw [cons,ih,List.length_cons,Semiring.pow_succ,CommRing.mul_comm]

theorem nonneg (p : ∀ i ∈ xs, 0≤f i) : 0≤pr xs f := by
  induction xs with
  | nil => rw [nil];grind only
  | cons i xs ih =>
    exact R.mul0 (p i (by simp)) (ih (fun t ht => p _ (List.mem_cons_of_mem _ ht)))

theorem le (p : ∀ i ∈ xs, 0≤f i) (h : ∀ i ∈ xs, f i≤g i) : pr xs f≤pr xs g := by
  induction xs with
  | nil => rw [nil,nil];exact le_refl _
  | cons i xs ih =>
    have pn := fun t ht => p t (List.mem_cons_of_mem i ht)
    have hn := fun t ht => h t (List.mem_cons_of_mem i ht)
    exact R.mono (h i (by simp)) (ih pn hn) (p _ (by simp))
      (nonneg (fun t ht => le_trans (pn t ht) (hn t ht)))

private theorem carry (x z : Real) (px : 0≤x) (pz : 0≤z)
    (p : ∀ i ∈ xs, 0≤f i)
    (s : x+sm xs f ≤ ((xs.length:Real)+1)*z) :
    x*pr xs f≤z^(xs.length+1) := by
  induction len : xs.length using Nat.strongRecOn generalizing xs x with
  | ind m ih =>
    subst m
    by_cases b : ∃ i ∈ xs, 0≤x+f i-z ∧ x*f i≤z*(x+f i-z)
    · obtain ⟨i,hi,pi,h⟩ := b
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
      have sub : ∀ j ∈ u++v, 0≤f j := by
        intro j hj
        exact p j (by simp at hj ⊢;grind only)
      have c : x+f i-z+sm (u++v) f ≤ (((u++v).length:Real)+1)*z := by
        simp only [sm.append,sm.cons,List.length_append,List.length_cons,
          Semiring.natCast_add,Semiring.natCast_succ] at s ⊢
        grind only
      have a := ih (u++v).length (by simp) (xs:=u++v) _ pi sub c rfl
      rw [append,cons,show (u++i::v).length=(u++v).length+1 by simp [Nat.add_assoc],Semiring.pow_succ]
      have l := R.mulR h (nonneg sub)
      have e := R.mulL a pz
      rw [append] at l e
      grind only
    · have lo (i) (hi : i ∈ xs) (t : z≤x) : z≤f i := by
        apply Classical.byContradiction
        intro no
        have := R.mul0 (show 0≤x-z by grind only) (show 0≤z-f i by grind only)
        have := p i hi
        exact b ⟨i,hi,by grind only,by grind only⟩
      have up : x≤z := by
        apply Classical.byContradiction
        intro no
        have := sm.above (fun i hi => lo i hi (by grind only))
        grind only
      have all (i) (hi : i ∈ xs) : f i≤z := by
        apply Classical.byContradiction
        intro no
        have := R.mul0 (show 0≤z-x by grind only) (show 0≤f i-z by grind only)
        exact b ⟨i,hi,by grind only,by grind only⟩
      have c := le (g:=fun _ => z) p all
      rw [const] at c
      rw [Semiring.pow_succ,CommRing.mul_comm _ z]
      exact R.mono up c px (R.pow0 pz _)

theorem amgm (pz : 0≤z) (p : ∀ i ∈ xs, 0≤f i) (s : sm xs f ≤ (xs.length:Real)*z) :
    pr xs f≤z^xs.length := by
  cases xs with
  | nil => rw [nil,List.length_nil,Semiring.pow_zero];exact le_refl _
  | cons i xs =>
    rw [sm.cons,List.length_cons,Semiring.natCast_succ] at s
    exact carry (f i) z (p _ (by simp)) pz (fun j hj => p _ (List.mem_cons_of_mem i hj)) s

end pr
end
end PathWeaverFormal.Roth
