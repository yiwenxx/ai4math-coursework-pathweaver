import PathWeaverFormal.KummerAlgebra

namespace PathWeaverFormal.KummerAlgebra
open Lean.Grind QuinticIterationEndToEnd
variable {k : Type} [Field k] {d : Nat}

/-- Pascal rows are computed in the base field. Verifying the two endpoint
    coefficients once gives the freshman's dream throughout the algebra. -/
private def nextRow {A : Type} [Add A] (carry : A) : List A → List A
  | [] => [carry]
  | c :: cs => (carry+c) :: nextRow c cs

def pascalRow (k : Type) [Add k] [OfNat k 0] [OfNat k 1] : Nat → List k
  | 0 => [1]
  | n+1 => nextRow 0 (pascalRow k n)

private theorem next_length (c : k) (cs : List k) : (nextRow c cs).length = cs.length+1 := by
  induction cs generalizing c with
  | nil => rfl
  | cons a cs ih => simp [nextRow, ih]

attribute [local instance] Semiring.natCast

private def entry : List k → Nat → k
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: cs, j+1 => entry cs j

private theorem entry_past (cs : List k) (j : Nat) (hj : cs.length ≤ j) : entry cs j = 0 := by
  induction cs generalizing j with
  | nil => rfl
  | cons a cs ih =>
    cases j with
    | zero => simp at hj
    | succ j => exact ih j (by simpa using hj)

private theorem next_first (c : k) (cs : List k) : entry (nextRow c cs) 0 = c + entry cs 0 := by
  cases cs <;> simp [nextRow, entry, AddCommMonoid.add_zero]

private theorem next_entry (c : k) (cs : List k) (j : Nat) :
    entry (nextRow c cs) (j+1) = entry cs j + entry cs (j+1) := by
  induction cs generalizing c j with
  | nil => simp [nextRow, entry, AddCommMonoid.add_zero]
  | cons a cs ih =>
    cases j with
    | zero => exact next_first a cs
    | succ j => exact ih a j

private abbrev coeff (k : Type) [Field k] (n j : Nat) := entry (pascalRow k n) j

private theorem row_length (n : Nat) : (pascalRow k n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascalRow, next_length, ih]

private theorem coeff_zero (n : Nat) : coeff k n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (next_first 0 _).trans ((AddCommMonoid.zero_add _).trans ih)

private theorem coeff_step (n j : Nat) : coeff k (n+1) (j+1) = coeff k n j + coeff k n (j+1) :=
  next_entry 0 _ _

private theorem coeff_last (n : Nat) : coeff k n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coeff_step, ih, show coeff k n (n+1) = 0 from entry_past _ _ (by simp [row_length]),
      AddCommMonoid.add_zero]

/-- The binomial identity j * choose(n,j) = n * choose(n-1,j-1). -/
private theorem weighted_coeff (n j : Nat) :
    ((j+1 : Nat):k) * coeff k (n+1) (j+1) = ((n+1 : Nat):k) * coeff k n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have h₁ : coeff k 1 (j+2) = 0 := entry_past _ _ (by rw [row_length]; omega)
      have h₀ : coeff k 0 (j+1) = 0 := entry_past _ _ (by rw [row_length]; omega)
      rw [h₁, h₀, Semiring.mul_zero, Semiring.mul_zero]
  | succ n ih =>
    have h := ih j
    rw [coeff_step (k := k) (n+1)]
    cases j with
    | zero =>
      simp only [coeff_zero, Semiring.natCast_succ] at *
      grind only
    | succ j =>
      have h' := ih j
      have hmid := coeff_step (k := k) n j
      simp only [Semiring.natCast_succ] at *
      grind only

private theorem entry_ext {as bs : List k} (len : as.length = bs.length)
    (eq : ∀ j, j < as.length → entry as j = entry bs j) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have head : a=b := eq 0 (by simp)
      have tail : as=bs := ih (by simpa using len) (fun j hj => eq (j+1) (by simpa using hj))
      rw [head, tail]

private theorem tail_entry (n j : Nat) : entry (List.replicate n (0:k) ++ [1]) j =
    if j=n then 1 else 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp [entry]
  | succ n ih => cases j <;> simp [List.replicate_succ, entry, ih]

/-- In prime characteristic the only nonzero entries of row p are its endpoints. -/
theorem prime_row {p : Nat} (pos : 0 < p) (zero : (p:k) = 0)
    (small : ∀ j, 0 < j → j < p → (j:k) ≠ 0) :
    pascalRow k p = 1 :: (List.replicate (p-1) 0 ++ [1]) := by
  apply entry_ext
  · simp [row_length]; omega
  intro j hj
  rw [row_length] at hj
  cases j with
  | zero => exact coeff_zero p
  | succ j =>
    change coeff k p (j+1) = entry (List.replicate (p-1) (0:k) ++ [1]) j
    rw [tail_entry]
    by_cases top : j+1=p
    · rw [top, coeff_last, ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]
      have h := weighted_coeff (k := k) (p-1) j
      rw [show p-1+1=p by omega, zero, Semiring.zero_mul] at h
      exact (field_mul_eq_zero h).resolve_left (small _ (by omega) (by omega))


private def homogeneous (P : Product k d) (x y : Element P) : List k → Element P
  | [] => 0
  | c :: cs => Element.scalar P c * y^cs.length + x * homogeneous P x y cs

private theorem eval_next (P : Product k d) (x y : Element P) (cs : List k) (b : k) :
    homogeneous P x y (nextRow b cs) =
      Element.scalar P b * y^cs.length + (x+y)*homogeneous P x y cs := by
  induction cs generalizing b with
  | nil => simp [nextRow, homogeneous, Semiring.pow_zero, Semiring.mul_one,
      Semiring.mul_zero, Semiring.add_zero]
  | cons c cs ih =>
    simp only [nextRow, homogeneous, next_length, Element.scalar_add, ih, List.length_cons,
      Semiring.pow_succ]
    grind only

private theorem eval_row (P : Product k d) (x y : Element P) (n : Nat) :
    homogeneous P x y (pascalRow k n) = (x+y)^n := by
  induction n with
  | zero => change 1 * y^(0:Nat) + x*0 = (x+y)^(0:Nat); grind only
  | succ n ih =>
    rw [pascalRow, eval_next, ih, Semiring.pow_succ]
    change 0 * _ + _ = _
    grind only

private theorem eval_tail (P : Product k d) (x y : Element P) (n : Nat) :
    homogeneous P x y (List.replicate n 0 ++ [1]) = x^n := by
  induction n with
  | zero => change 1*y^(0:Nat) + x*0 = x^(0:Nat); grind only
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, homogeneous, ih, Semiring.pow_succ]
    change 0 * _ + _ = _
    grind only

private theorem freshman (P : Product k d) {p : Nat} (pos : 0 < p)
    (row : pascalRow k p = 1 :: (List.replicate (p-1) 0 ++ [1])) (x y : Element P) :
    (x+y)^p = x^p + y^p := by
  rw [← eval_row, row, homogeneous, eval_tail]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  change 1*y^(p-1+1) + x*x^(p-1) = _
  rw [Semiring.one_mul, CommSemiring.mul_comm x, ← Semiring.pow_succ, Nat.sub_add_cancel pos,
    Semiring.add_comm]

theorem frobenius_natCast (P : Product k d) (hd : 0 < d) {p : Nat} (pos : 0 < p)
    (row : pascalRow k p = 1 :: (List.replicate (p-1) 0 ++ [1])) (m : Nat) :
    (m:k)^p = (m:k) := by
  induction m with
  | zero =>
    rw [Semiring.natCast_zero, show p = (p-1)+1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  | succ m ih =>
    rw [Semiring.natCast_succ]
    have h := freshman P pos row (Element.scalar P (m:k)) (Element.scalar P 1)
    rw [← Element.scalar_add, Element.scalar_pow, Element.scalar_pow, Element.scalar_pow,
      ih, Semiring.one_pow, ← Element.scalar_add] at h
    exact congrArg (fun x : Element P => x.coeff ⟨0,hd⟩) h


def basis (P : Product k d) (j : Fin d) : Element P := ⟨fun i => if i=j then 1 else 0⟩

private def diagonal (P : Product k d) (w : Fin d → k) (x : Element P) : Element P :=
  ⟨fun i => w i * x.coeff i⟩

private theorem diagonal_add (P : Product k d) (w : Fin d → k) (x y : Element P) :
    diagonal P w (x+y) = diagonal P w x + diagonal P w y :=
  Element.ext_coeff (fun _ => Semiring.left_distrib ..)

private theorem diagonal_iter (P : Product k d) (w : Fin d → k) (x : Element P) (n : Nat) (i) :
    (iterN (diagonal P w) n x).coeff i = (w i)^n*x.coeff i := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.one_mul]; rfl
  | succ n ih =>
    change w i * (iterN (diagonal P w) n x).coeff i = _
    rw [ih, Semiring.pow_succ]
    grind only

private def prefixSum (P : Product k d) (x : Element P) : Nat → Element P
  | 0 => 0
  | n+1 => prefixSum P x n + if h : n < d then
      Element.scalar P (x.coeff ⟨n,h⟩) * basis P ⟨n,h⟩ else 0

private theorem prefix_coeff (P : Product k d) (x : Element P) (n : Nat) (i : Fin d) :
    (prefixSum P x n).coeff i = if i.val < n then x.coeff i else 0 := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum, Element.coeff_add, ih]
    by_cases hn : n < d
    · simp only [hn, ↓reduceDIte, Element.scalar_mul]
      by_cases eq : i.val = n
      · have same : i = ⟨n,hn⟩ := Fin.ext eq
        subst i
        simp [basis, Semiring.mul_one, AddCommMonoid.zero_add]
      · have ne : i ≠ ⟨n,hn⟩ := fun h => eq (congrArg Fin.val h)
        simp [basis, ne, Semiring.mul_zero, Semiring.add_zero, show (i.val < n+1) ↔ i.val < n by omega]
    · simp only [hn, ↓reduceDIte, Element.coeff_zero, Semiring.add_zero]
      have := i.isLt
      simp [show i.val < n by omega, show i.val < n+1 by omega]

/-- Check the p-power on d basis vectors. Additivity follows from the
    scalar Pascal row, and scalar coefficients are fixed by assumption. -/
def cyclicOfBasis {p d : Nat} (P : Product k d) (w : Fin d → k) (hd : 0 < d)
    (pp : 0 < p) (qsize : 2 < p^d)
    (row : pascalRow k p = 1 :: (List.replicate (p-1) 0 ++ [1]))
    (fermat : ∀ a : k, a^p = a)
    (onBasis : ∀ i, (basis P i)^p = Element.scalar P (w i) * basis P i)
    (w0 : w ⟨0,hd⟩ = 1) (order : ∀ i, (w i)^d = 1)
    (off : ∀ i, i.val ≠ 0 → w i ≠ 1) : CyclicExt k d := by
  apply cyclicOfFrobenius P hd qsize pp (diagonal P w)
  · intro x
    have part (n) : diagonal P w (prefixSum P x n) = (prefixSum P x n)^p := by
      induction n with
      | zero =>
        rw [prefixSum, show p = (p-1)+1 by omega, Semiring.pow_succ, Semiring.mul_zero]
        exact Element.ext_coeff (fun i => by simp [diagonal, Semiring.mul_zero])
      | succ n ih =>
        rw [prefixSum, diagonal_add, freshman P pp row, ih]
        apply congrArg (_ + ·)
        split
        next hn =>
          rw [CommSemiring.mul_pow, Element.scalar_pow, fermat, onBasis]
          apply Element.ext_coeff; intro i
          simp only [diagonal, Element.scalar_mul, basis]
          split <;> grind only
        next =>
          rw [show p = (p-1)+1 by omega, Semiring.pow_succ, Semiring.mul_zero]
          exact Element.ext_coeff (fun i => by simp [diagonal, Semiring.mul_zero])
    have all : prefixSum P x d = x := Element.ext_coeff (fun i => by simp only [prefix_coeff, i.isLt, ↓reduceIte])
    simpa only [all] using part d
  · intro x; apply Element.ext_coeff; intro i; rw [diagonal_iter, order, Semiring.one_mul]
  · intro x fixed
    refine ⟨x.coeff ⟨0,hd⟩, Element.ext_coeff (fun i => ?_)⟩
    by_cases hi : i.val = 0
    · have same : i = ⟨0,hd⟩ := Fin.ext hi
      subst i; simp [Element.scalar]
    · have eq := congrArg (fun y : Element P => y.coeff i) fixed
      change w i * x.coeff i = x.coeff i at eq
      have z : (w i - 1) * x.coeff i = 0 := by grind only
      rcases field_mul_eq_zero z with h | h
      · exact False.elim (off i hi (by grind only))
      · simp [Element.scalar, hi, h]
  · intro a; apply Element.ext_coeff; intro i
    by_cases hi : i.val = 0
    · have same : i = ⟨0,hd⟩ := Fin.ext hi
      subst i; simp [diagonal, Element.scalar, w0, Semiring.one_mul]
    · simp [diagonal, Element.scalar, hi, Semiring.mul_zero]
  · exact diagonal_add P w
  · intro x; exact Element.ext_coeff (fun i => Ring.mul_neg ..)

#print axioms cyclicOfBasis

end PathWeaverFormal.KummerAlgebra
