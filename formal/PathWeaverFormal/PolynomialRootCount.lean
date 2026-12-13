import PathWeaverFormal.KummerAlgebra

namespace PathWeaverFormal.PolynomialRootCount
open Lean.Grind QuinticIterationEndToEnd
variable {k : Type} [Field k]

/-- Ascending coefficients of a monic polynomial, with its leading 1 implicit. -/
private def eval (x : k) : List k → k
  | [] => 1
  | a :: cs => a + x * eval x cs

/-- Synthetic division by X-r. The leading coefficient is again implicit. -/
private def quotient (r : k) : List k → List k
  | [] => []
  | [_] => []
  | _ :: b :: cs => eval r (b::cs) :: quotient r (b::cs)

private theorem quotient_length (r : k) (a : k) (cs : List k) :
    (quotient r (a::cs)).length = cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons b cs ih => simp [quotient, ih]

private theorem difference (r x a : k) (cs : List k) :
    eval x (a::cs) - eval r (a::cs) = (x-r) * eval x (quotient r (a::cs)) := by
  induction cs generalizing a with
  | nil => simp [eval, quotient, Semiring.mul_one]; grind only
  | cons b cs ih =>
    have h := ih b
    change (a+x*eval x (b::cs)) - (a+r*eval r (b::cs)) =
      (x-r)*(eval r (b::cs) + x*eval x (quotient r (b::cs)))
    grind only

private theorem roots_le (cs roots : List k) (distinct : roots.Nodup)
    (vanish : ∀ x ∈ roots, eval x cs = 0) : roots.length ≤ cs.length := by
  induction roots generalizing cs with
  | nil => simp
  | cons r roots ih =>
    have hr := vanish r (by simp)
    cases cs with
    | nil => exact False.elim (Field.zero_ne_one hr.symm)
    | cons a cs =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
      have bound := ih (quotient r (a::cs)) tail (by
        intro x hx
        have h := difference r x a cs
        rw [hr, vanish x (by simp [hx])] at h
        apply (field_mul_eq_zero (a := x-r) (by simpa only [AddCommGroup.sub_self] using h.symm)).resolve_left
        intro eq
        have same : x=r := by grind only
        exact fresh (same ▸ hx))
      simpa [quotient_length] using Nat.succ_le_succ bound

omit [Field k] in
private theorem split_length (xs : List k) (test : k → Bool) :
    xs.length = (xs.filter test).length + (xs.filter (fun x => !(test x))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : test a <;> simp [h] <;> omega

private theorem avoid (A B xs : List k) (distinct : xs.Nodup)
    (size : A.length + B.length < xs.length) : ∃ x ∈ xs, eval x A ≠ 0 ∧ eval x B ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro bad
  let test := fun x => decide (eval x A = 0)
  have first := roots_le A (xs.filter test) (List.Pairwise.filter test distinct) (by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  have second := roots_le B (xs.filter (fun x => !(test x))) (List.Pairwise.filter _ distinct) (by
    intro x hx
    obtain ⟨mem, neg⟩ := List.mem_filter.mp hx
    have outside : eval x A ≠ 0 := by simpa [test] using neg
    exact Classical.byContradiction (fun h => bad ⟨x,mem,outside,h⟩))
  have := split_length xs test
  omega

private theorem monomial (x : k) (n : Nat) : eval x (List.replicate n 0) = x^n := by
  induction n with
  | zero => exact (Semiring.pow_zero _).symm
  | succ n ih => rw [List.replicate_succ, eval, AddCommMonoid.zero_add, ih, Semiring.pow_succ,
      CommSemiring.mul_comm x]

/-- The polynomials X(X^a-1) and X^b-1 together exclude at most a+b+1 elements. -/
theorem exists_avoiding_powers (xs : List k) (distinct : xs.Nodup) {a b : Nat}
    (pa : 0<a) (pb : 0<b) (size : a+b+1 < xs.length) :
    ∃ g : k, g ≠ 0 ∧ g^a ≠ 1 ∧ g^b ≠ 1 := by
  let binomial (e : Nat) := (-1 : k) :: List.replicate (e-1) 0
  have formula (x : k) (e : Nat) (pe : 0<e) : eval x (binomial e) = x^e-1 := by
    change -1+x*eval x (List.replicate (e-1) 0) = _
    rw [monomial, CommSemiring.mul_comm x, ← Semiring.pow_succ, Nat.sub_add_cancel pe]
    grind only
  obtain ⟨g, _, hu, hv⟩ := avoid (0 :: binomial a) (binomial b) xs distinct (by
    simp only [binomial, List.length_cons, List.length_replicate]
    omega)
  rw [eval, AddCommMonoid.zero_add, formula g a pa] at hu
  rw [formula g b pb] at hv
  exact ⟨g, fun eq => hu (by rw [eq, Semiring.zero_mul]),
    fun eq => hu (by rw [eq, AddCommGroup.sub_self, Semiring.mul_zero]),
    fun eq => hv (by rw [eq, AddCommGroup.sub_self])⟩

#print axioms exists_avoiding_powers
end PathWeaverFormal.PolynomialRootCount
