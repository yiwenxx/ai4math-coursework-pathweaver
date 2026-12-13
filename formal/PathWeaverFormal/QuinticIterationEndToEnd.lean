import PathWeaverFormal.QuinticLift
import PathWeaverFormal.QuinticPairs
import PathWeaverFormal.QuinticComposition

namespace PathWeaverFormal.QuinticIterationEndToEnd

open Lean.Grind PathWeaverFormal.QuinticLift PathWeaverFormal.QuinticPairs
open PathWeaverFormal.QuinticComposition

/-!
# End-to-End Lean 4 Formalization of the 5/21 Iterated Quintic Lift

This module instantiates `QuinticComposition.Kernel` and `QuinticComposition.cubicSeed`
directly from cyclic degree-3 and degree-5 Galois field extensions over any field `k`
of characteristic greater than 5, proves Frobenius invariance of the ten-coordinate
quintic secondary polynomial `QuinticPairs.fifteenSecondary`, bridges it to concrete
coordinate spaces `Fin D → k` and `Fin R → k`, and proves:

1. `quintic_46_11`: an explicit ABBA-free coloring `(Fin 46 → k) → (Fin 11 → k)`;
2. `quintic_iterated_tower`: for every `j : Nat`, an explicit ABBA-free coloring
   `(Fin (iterD j) → k) → (Fin (iterR j) → k)` satisfying `iterD (j+1) = 10 * iterD j + 6`,
   `iterR (j+1) = 10 * iterR j + 1`, `3 * iterD j + 2 = 14 * 10^j`,
   `9 * iterR j + 1 = 10^(j+1)`, and `21 * iterR j = 5 * iterD j + 1`;
3. `quintic_comb_family`: for every `m : Nat`, an explicit ABBA-free coloring
   `(Fin (42 * m + 4) → k) → (Fin (10 * m + 1) → k)`.
-/

section FieldExtensions

/-- Characteristic greater than 5 in a field `k`. -/
structure CharGt5 (k : Type) [Field k] : Prop where
  two_ne_zero : (2 : k) ≠ 0
  three_ne_zero : (3 : k) ≠ 0
  five_ne_zero : (5 : k) ≠ 0

theorem field_mul_eq_zero {F : Type} [Field F] {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hmul : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun z => a⁻¹ * z) h
    have hinv : a⁻¹ * a = 1 := Field.inv_mul_cancel ha
    grind only

theorem charGt5_fifteen_ne_zero {k : Type} [Field k] (hc : CharGt5 k) : (15 : k) ≠ 0 := by
  intro h
  have hfac : (3 : k) * (5 : k) = 0 := by grind only
  rcases field_mul_eq_zero hfac with h3 | h5
  · exact hc.three_ne_zero h3
  · exact hc.five_ne_zero h5

theorem charGt5_regular192 {k : Type} [Field k] (hc : CharGt5 k) : Regular192 k := by
  intro z hz
  have h192 : (192 : k) ≠ 0 := by
    intro h0
    have hpow : (2 : k) * ((2 : k) * ((2 : k) * ((2 : k) * ((2 : k) * ((2 : k) * (3 : k)))))) = 0 := by
      grind only
    rcases field_mul_eq_zero hpow with h2 | hpow
    · exact hc.two_ne_zero h2
    rcases field_mul_eq_zero hpow with h2 | hpow
    · exact hc.two_ne_zero h2
    rcases field_mul_eq_zero hpow with h2 | hpow
    · exact hc.two_ne_zero h2
    rcases field_mul_eq_zero hpow with h2 | hpow
    · exact hc.two_ne_zero h2
    rcases field_mul_eq_zero hpow with h2 | hpow
    · exact hc.two_ne_zero h2
    rcases field_mul_eq_zero hpow with h2 | h3
    · exact hc.two_ne_zero h2
    · exact hc.three_ne_zero h3
  rcases field_mul_eq_zero hz with h0 | hz0
  · exact False.elim (h192 h0)
  · exact hz0

/-- Pure Lean 4 `n`-fold function iteration (avoids Mathlib dependency). -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterN f n x)

/-- A degree-`d` cyclic Galois extension `E/k` equipped with its Frobenius
    automorphism `σ`, fixed-field descent, and a `k`-linear coordinate basis `Fin d ≃ E`. -/
structure CyclicExt (k : Type) [Field k] (d : Nat) where
  E : Type
  fieldE : Field E
  ι : k → E
  ι_zero : ι 0 = 0
  ι_one : ι 1 = 1
  ι_add : ∀ a b, ι (a + b) = ι a + ι b
  ι_mul : ∀ a b, ι (a * b) = ι a * ι b
  ι_neg : ∀ a, ι (-a) = -ι a
  ι_inj : ∀ a b, ι a = ι b → a = b
  σ : E → E
  σ_zero : σ 0 = 0
  σ_one : σ 1 = 1
  σ_add : ∀ x y, σ (x + y) = σ x + σ y
  σ_mul : ∀ x y, σ (x * y) = σ x * σ y
  σ_neg : ∀ x, σ (-x) = -σ x
  σ_pow : ∀ x, iterN σ d x = x
  σ_ι : ∀ a, σ (ι a) = ι a
  desc : ∀ x, σ x = x → ∃ a : k, ι a = x
  toCoord : E → (Fin d → k)
  ofCoord : (Fin d → k) → E
  left_inv : ∀ x, ofCoord (toCoord x) = x
  right_inv : ∀ v, toCoord (ofCoord v) = v
  ofCoord_zero : ofCoord (fun _ => 0) = 0
  ofCoord_add : ∀ u v, ofCoord (fun i => u i + v i) = ofCoord u + ofCoord v
  ofCoord_smul : ∀ (a : k) v, ofCoord (fun i => a * v i) = ι a * ofCoord v

attribute [instance] CyclicExt.fieldE

namespace CyclicExt

variable {k : Type} [Field k] {d : Nat} (ext : CyclicExt k d)

noncomputable def descVal (x : ext.E) (hx : ext.σ x = x) : k :=
  Classical.choose (ext.desc x hx)

theorem ι_descVal (x : ext.E) (hx : ext.σ x = x) : ext.ι (ext.descVal x hx) = x :=
  Classical.choose_spec (ext.desc x hx)

theorem ι_sub (a b : k) : ext.ι (a - b) = ext.ι a - ext.ι b := by
  have h : a - b = a + (-b) := by grind only
  rw [h, ext.ι_add, ext.ι_neg]
  grind only

theorem σ_sub (x y : ext.E) : ext.σ (x - y) = ext.σ x - ext.σ y := by
  have h : x - y = x + (-y) := by grind only
  rw [h, ext.σ_add, ext.σ_neg]
  grind only

theorem iterN_zero : ∀ n : Nat, iterN ext.σ n 0 = 0
  | 0 => rfl
  | n + 1 => by
      dsimp only [iterN]
      rw [iterN_zero n, ext.σ_zero]

theorem iterN_succ_right (x : ext.E) : ∀ n : Nat, iterN ext.σ (n + 1) x = iterN ext.σ n (ext.σ x)
  | 0 => rfl
  | n + 1 => congrArg ext.σ (iterN_succ_right x n)

theorem σ_eq_zero (hd : d > 0) {x : ext.E} (hx : ext.σ x = 0) : x = 0 := by
  cases d with
  | zero => omega
  | succ m =>
      have hpow := ext.σ_pow x
      rw [iterN_succ_right ext x m, hx, iterN_zero ext m] at hpow
      exact hpow.symm

theorem ι_two : ext.ι (2 : k) = (2 : ext.E) := by
  have h1 : (2 : k) = 1 + 1 := by grind only
  have h2 : (2 : ext.E) = 1 + 1 := by grind only
  rw [h1, h2, ext.ι_add, ext.ι_one]

theorem ι_three : ext.ι (3 : k) = (3 : ext.E) := by
  have h1 : (3 : k) = 2 + 1 := by grind only
  have h2 : (3 : ext.E) = 2 + 1 := by grind only
  rw [h1, h2, ext.ι_add, ext.ι_two, ext.ι_one]

theorem ι_eight : ext.ι (8 : k) = (8 : ext.E) := by
  have h1 : (8 : k) = 2 * (2 * 2) := by grind only
  have h2 : (8 : ext.E) = 2 * (2 * 2) := by grind only
  rw [h1, h2, ext.ι_mul, ext.ι_mul, ext.ι_two]

theorem ι_nine : ext.ι (9 : k) = (9 : ext.E) := by
  have h1 : (9 : k) = 3 * 3 := by grind only
  have h2 : (9 : ext.E) = 3 * 3 := by grind only
  rw [h1, h2, ext.ι_mul, ext.ι_three]

theorem ι_2880 : ext.ι (2880 : k) = (2880 : ext.E) := by
  have h1 : (2880 : k) = (8 * 8 * 9) * (3 + 2) := by grind only
  have h2 : (2880 : ext.E) = (8 * 8 * 9) * (3 + 2) := by grind only
  rw [h1, h2, ext.ι_mul, ext.ι_mul, ext.ι_mul, ext.ι_add, ext.ι_eight, ext.ι_nine, ext.ι_three, ext.ι_two]

theorem σ_three : ext.σ (3 : ext.E) = 3 := by rw [← ext.ι_three, ext.σ_ι]
theorem σ_eight : ext.σ (8 : ext.E) = 8 := by rw [← ext.ι_eight, ext.σ_ι]
theorem σ_nine : ext.σ (9 : ext.E) = 9 := by rw [← ext.ι_nine, ext.σ_ι]

theorem toCoord_zero : ext.toCoord 0 = fun _ => 0 := by
  rw [← ext.ofCoord_zero, ext.right_inv]

theorem toCoord_add (x y : ext.E) :
    ext.toCoord (x + y) = fun i => ext.toCoord x i + ext.toCoord y i := by
  have h := ext.ofCoord_add (ext.toCoord x) (ext.toCoord y)
  rw [ext.left_inv, ext.left_inv] at h
  rw [← h, ext.right_inv]

theorem toCoord_smul (a : k) (x : ext.E) :
    ext.toCoord (ext.ι a * x) = fun i => a * ext.toCoord x i := by
  have h := ext.ofCoord_smul a (ext.toCoord x)
  rw [ext.left_inv] at h
  rw [← h, ext.right_inv]

theorem toCoord_inj {x y : ext.E} (h : ext.toCoord x = ext.toCoord y) : x = y := by
  rw [← ext.left_inv x, ← ext.left_inv y, h]

end CyclicExt

end FieldExtensions

section CubicSeedInstantiation

variable {k : Type} [Field k] (E3 : CyclicExt k 3)

def cubicLines : Lines k where
  Point := E3.E
  Step := E3.E
  zero := 0
  along x h j := x + E3.ι j * h
  stationary x j := by
    change x + E3.ι j * 0 = x
    grind only

def norm3E (x : E3.E) : E3.E :=
  x * E3.σ x * E3.σ (E3.σ x)

theorem norm3E_fixed (x : E3.E) : E3.σ (norm3E E3 x) = norm3E E3 x := by
  have h3 : E3.σ (E3.σ (E3.σ x)) = x := E3.σ_pow x
  unfold norm3E
  rw [E3.σ_mul, E3.σ_mul, h3]
  grind only

noncomputable def norm3 (x : E3.E) : k :=
  E3.descVal (norm3E E3 x) (norm3E_fixed E3 x)

theorem norm3_anisotropic (h : E3.E) (hz : norm3 E3 h = 0) : h = 0 := by
  have hE : norm3E E3 h = 0 := by
    rw [← E3.ι_descVal (norm3E E3 h) (norm3E_fixed E3 h), ← E3.ι_zero]
    exact congrArg E3.ι hz
  unfold norm3E at hE
  rcases field_mul_eq_zero hE with h12 | h3
  · rcases field_mul_eq_zero h12 with h1 | h2
    · exact h1
    · exact E3.σ_eq_zero (by omega) h2
  · exact E3.σ_eq_zero (by omega) (E3.σ_eq_zero (by omega) h3)

theorem norm3_along_line (x h : E3.E) :
    ∃ b c : k, ∀ j : k,
      norm3 E3 ((cubicLines E3).along x h j) = primaryLine (norm3 E3 x) b c (norm3 E3 h) j := by
  let s1 := E3.σ
  let s2 := fun z => E3.σ (E3.σ z)
  have h3x : E3.σ (s2 x) = x := E3.σ_pow x
  have h3h : E3.σ (s2 h) = h := E3.σ_pow h
  let bE : E3.E := x * s1 x * s2 h + x * s1 h * s2 x + h * s1 x * s2 x
  let cE : E3.E := x * s1 h * s2 h + h * s1 x * s2 h + h * s1 h * s2 x
  have hb : E3.σ bE = bE := by
    dsimp only [bE, s1, s2]
    simp only [E3.σ_add, E3.σ_mul]
    rw [show E3.σ (E3.σ (E3.σ x)) = x from h3x, show E3.σ (E3.σ (E3.σ h)) = h from h3h]
    grind only
  have hc : E3.σ cE = cE := by
    dsimp only [cE, s1, s2]
    simp only [E3.σ_add, E3.σ_mul]
    rw [show E3.σ (E3.σ (E3.σ x)) = x from h3x, show E3.σ (E3.σ (E3.σ h)) = h from h3h]
    grind only
  refine ⟨E3.descVal bE hb, E3.descVal cE hc, ?_⟩
  intro j
  apply E3.ι_inj
  unfold primaryLine norm3
  simp only [E3.ι_add, E3.ι_mul, E3.ι_descVal,
    show E3.ι (j ^ 2) = E3.ι j ^ 2 by
      rw [show j ^ 2 = j * j by grind only, E3.ι_mul]; grind only,
    show E3.ι (j ^ 3) = E3.ι j ^ 3 by
      rw [show j ^ 3 = j * (j * j) by grind only, E3.ι_mul, E3.ι_mul]; grind only]
  change norm3E E3 (x + E3.ι j * h) = _
  unfold norm3E
  simp only [E3.σ_add, E3.σ_mul, E3.σ_ι]
  dsimp only [bE, cE, s1, s2]
  grind only

noncomputable def cubicFieldSeed : Coloring k :=
  cubicSeed (cubicLines E3) (norm3 E3)

theorem cubicFieldSeed_separates (hchar : CharGt5 k) : Separates (cubicFieldSeed E3) :=
  cubicSeedSeparates (cubicLines E3) (norm3 E3) (norm3 E3)
    (norm3_along_line E3) (norm3_anisotropic E3) (charGt5_regular192 hchar)

end CubicSeedInstantiation

section QuinticKernelInstantiation

variable {k : Type} [Field k] (E5 : CyclicExt k 5)

def quinticLines : Lines k where
  Point := E5.E
  Step := E5.E
  zero := 0
  along x h j := x + E5.ι j * h
  stationary x j := by
    change x + E5.ι j * 0 = x
    grind only

private abbrev s1 (x : E5.E) : E5.E := E5.σ x
private abbrev s2 (x : E5.E) : E5.E := E5.σ (E5.σ x)
private abbrev s3 (x : E5.E) : E5.E := E5.σ (E5.σ (E5.σ x))
private abbrev s4 (x : E5.E) : E5.E := E5.σ (E5.σ (E5.σ (E5.σ x)))

private theorem s5 (x : E5.E) : E5.σ (s4 E5 x) = x :=
  E5.σ_pow x

def embedCol (t : E5.E) : Column E5.E :=
  ⟨t, s1 E5 t, s2 E5 t, s3 E5 t, s4 E5 t⟩

/-- Embedding `T × T ≃ V` into the ten unordered distinct index pairs via the
    two length-5 Frobenius orbits `{0,1}` (adjacent) and `{0,2}` (jump-2). -/
def embedRow (v : E5.E × E5.E) : Row E5.E where
  x01 := v.1
  x12 := s1 E5 v.1
  x23 := s2 E5 v.1
  x34 := s3 E5 v.1
  x04 := s4 E5 v.1
  x02 := v.2
  x13 := s1 E5 v.2
  x24 := s2 E5 v.2
  x03 := s3 E5 v.2
  x14 := s4 E5 v.2

theorem fifteenSecondary_fixed (v : E5.E × E5.E) (t : E5.E) :
    E5.σ (fifteenSecondary (embedRow E5 v) (embedCol E5 t)) =
      fifteenSecondary (embedRow E5 v) (embedCol E5 t) := by
  unfold fifteenSecondary embedRow embedCol
  simp only [s1, s2, s3, s4, E5.σ_add, E5.σ_sub, E5.σ_mul, E5.σ_three, E5.σ_nine]
  rw [show E5.σ (E5.σ (E5.σ (E5.σ (E5.σ v.1)))) = v.1 from s5 E5 v.1,
      show E5.σ (E5.σ (E5.σ (E5.σ (E5.σ v.2)))) = v.2 from s5 E5 v.2,
      show E5.σ (E5.σ (E5.σ (E5.σ (E5.σ t)))) = t from s5 E5 t]
  grind only

def norm5E (s : E5.E) : E5.E :=
  s * s1 E5 s * s2 E5 s * s3 E5 s * s4 E5 s

theorem norm5E_fixed (s : E5.E) : E5.σ (norm5E E5 s) = norm5E E5 s := by
  unfold norm5E
  simp only [s1, s2, s3, s4, E5.σ_mul]
  rw [show E5.σ (E5.σ (E5.σ (E5.σ (E5.σ s)))) = s from s5 E5 s]
  grind only

noncomputable def norm5 (s : E5.E) : k :=
  E5.descVal (norm5E E5 s) (norm5E_fixed E5 s)

theorem norm5_anisotropic (s : E5.E) (hz : norm5 E5 s = 0) : s = 0 := by
  have hE : norm5E E5 s = 0 := by
    rw [← E5.ι_descVal (norm5E E5 s) (norm5E_fixed E5 s), ← E5.ι_zero]
    exact congrArg E5.ι hz
  unfold norm5E at hE
  rcases field_mul_eq_zero hE with h1234 | h5
  · rcases field_mul_eq_zero h1234 with h123 | h4
    · rcases field_mul_eq_zero h123 with h12 | h3
      · rcases field_mul_eq_zero h12 with h1 | h2
        · exact h1
        · exact E5.σ_eq_zero (by omega) h2
      · exact E5.σ_eq_zero (by omega) (E5.σ_eq_zero (by omega) h3)
    · exact E5.σ_eq_zero (by omega) (E5.σ_eq_zero (by omega) (E5.σ_eq_zero (by omega) h4))
  · exact E5.σ_eq_zero (by omega) (E5.σ_eq_zero (by omega) (E5.σ_eq_zero (by omega) (E5.σ_eq_zero (by omega) h5)))

/-- Base-field coordinate isomorphism between `Rows k = Fin 10 → k` and `E5.E × E5.E`. -/
def rowsToPair (v : Rows k) : E5.E × E5.E :=
  (E5.ofCoord (fun i : Fin 5 => v ⟨i.val, by omega⟩),
   E5.ofCoord (fun i : Fin 5 => v ⟨i.val + 5, by omega⟩))

def pairToRows (p : E5.E × E5.E) : Rows k :=
  fun i =>
    if h : i.val < 5 then
      E5.toCoord p.1 ⟨i.val, h⟩
    else
      E5.toCoord p.2 ⟨i.val - 5, by omega⟩

theorem rowsToPair_pairToRows (p : E5.E × E5.E) : rowsToPair E5 (pairToRows E5 p) = p := by
  apply Prod.ext
  · unfold rowsToPair pairToRows
    simp only [Fin.is_lt, dite_true]
    exact E5.left_inv p.1
  · unfold rowsToPair pairToRows
    have hsub : (fun i : Fin 5 =>
        if h : i.val + 5 < 5 then E5.toCoord p.1 ⟨i.val + 5, h⟩
        else E5.toCoord p.2 ⟨i.val + 5 - 5, by omega⟩) = E5.toCoord p.2 := by
      funext i
      have hnot : ¬ (i.val + 5 < 5) := by omega
      simp only [hnot, dite_false]
      congr 1
    rw [hsub]
    exact E5.left_inv p.2

theorem rowsToPair_add_smul (v w : Rows k) (c : k) :
    rowsToPair E5 (fun i => v i + c * w i) =
      ((rowsToPair E5 v).1 + E5.ι c * (rowsToPair E5 w).1,
       (rowsToPair E5 v).2 + E5.ι c * (rowsToPair E5 w).2) := by
  apply Prod.ext
  · unfold rowsToPair
    dsimp only
    rw [E5.ofCoord_add, E5.ofCoord_smul]
  · unfold rowsToPair
    dsimp only
    rw [E5.ofCoord_add, E5.ofCoord_smul]

def QPair (t : E5.E) : E5.E × E5.E :=
  (t * s1 E5 t, t * s2 E5 t)

def crossPair (u s : E5.E) : E5.E × E5.E :=
  (u * s1 E5 s + s * s1 E5 u, u * s2 E5 s + s * s2 E5 u)

def QRows (t : E5.E) : Rows k :=
  pairToRows E5 (QPair E5 t)

def crossRows (u s : E5.E) : Rows k :=
  pairToRows E5 (crossPair E5 u s)

theorem QRows_expand (u s : E5.E) (j : k) (i : Fin 10) :
    QRows E5 ((quinticLines E5).along u s j) i =
      QRows E5 u i + j * crossRows E5 u s i + j ^ 2 * QRows E5 s i := by
  have hpair :
      QPair E5 (u + E5.ι j * s) =
        ((QPair E5 u).1 + E5.ι j * (crossPair E5 u s).1 + E5.ι (j ^ 2) * (QPair E5 s).1,
         (QPair E5 u).2 + E5.ι j * (crossPair E5 u s).2 + E5.ι (j ^ 2) * (QPair E5 s).2) := by
    have hj2 : E5.ι (j ^ 2) = E5.ι j * E5.ι j := by
      rw [show j ^ 2 = j * j by grind only, E5.ι_mul]
    apply Prod.ext
    · unfold QPair crossPair
      simp only [s1, E5.σ_add, E5.σ_mul, E5.σ_ι, hj2]
      grind only
    · unfold QPair crossPair
      simp only [s2, E5.σ_add, E5.σ_mul, E5.σ_ι, hj2]
      grind only
  change pairToRows E5 (QPair E5 (u + E5.ι j * s)) i = _
  rw [hpair]
  unfold QRows crossRows pairToRows
  by_cases hi : i.val < 5
  · simp only [hi, dite_true, E5.toCoord_add, E5.toCoord_smul]
  · simp only [hi, dite_false, E5.toCoord_add, E5.toCoord_smul]

theorem crossRows_zero (u : E5.E) (i : Fin 10) : crossRows E5 u 0 i = 0 := by
  have hz : crossPair E5 u 0 = (0, 0) := by
    apply Prod.ext <;> unfold crossPair <;> simp only [s1, s2, E5.σ_zero] <;> grind only
  unfold crossRows
  rw [hz]
  unfold pairToRows
  by_cases hi : i.val < 5
  · simp only [hi, dite_true, E5.toCoord_zero]
  · simp only [hi, dite_false, E5.toCoord_zero]

theorem embedRow_outer_shift (v : Rows k) (s : E5.E) :
    embedRow E5 (rowsToPair E5 (fun i => v i + 8 * QRows E5 s i)) =
      outer (embedRow E5 (rowsToPair E5 v)) (embedCol E5 s) := by
  rw [rowsToPair_add_smul, show rowsToPair E5 (QRows E5 s) = QPair E5 s from
    rowsToPair_pairToRows E5 (QPair E5 s)]
  unfold embedRow outer embedCol QPair
  simp only [s1, s2, s3, s4, E5.σ_add, E5.σ_mul, E5.ι_eight, E5.σ_eight]
  rw [show E5.σ (E5.σ (E5.σ (E5.σ (E5.σ s)))) = s from s5 E5 s]
  congr 1 <;> grind only

theorem embedCol_along (u s : E5.E) (j : k) :
    embedCol E5 ((quinticLines E5).along u s j) = along (embedCol E5 u) (embedCol E5 s) (E5.ι j) := by
  unfold embedCol along quinticLines
  simp only [s1, s2, s3, s4, E5.σ_add, E5.σ_mul, E5.σ_ι]

noncomputable def quinticSecondary (v : Rows k) (t : E5.E) : k :=
  E5.descVal (fifteenSecondary (embedRow E5 (rowsToPair E5 v)) (embedCol E5 t))
    (fifteenSecondary_fixed E5 (rowsToPair E5 v) t) / 15

theorem quinticSecondary_reflected (hchar : CharGt5 k) (v : Rows k) (u s : E5.E) :
    quinticSecondary E5 (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s 3) -
      quinticSecondary E5 (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s (-3)) -
      3 * (quinticSecondary E5 v ((quinticLines E5).along u s 1) -
           quinticSecondary E5 v ((quinticLines E5).along u s (-1))) =
      -192 * norm5 E5 s := by
  have h15 : (15 : k) ≠ 0 := charGt5_fifteen_ne_zero hchar
  let f (w : Rows k) (t : E5.E) : k :=
    E5.descVal (fifteenSecondary (embedRow E5 (rowsToPair E5 w)) (embedCol E5 t))
      (fifteenSecondary_fixed E5 (rowsToPair E5 w) t)
  have hf_diff :
      f (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s 3) -
        f (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s (-3)) -
        3 * (f v ((quinticLines E5).along u s 1) - f v ((quinticLines E5).along u s (-1))) =
        -2880 * norm5 E5 s := by
    apply E5.ι_inj
    simp only [E5.ι_sub, E5.ι_mul, E5.ι_neg, E5.ι_three, E5.ι_2880]
    dsimp only [f]
    unfold norm5
    rw [E5.ι_descVal, E5.ι_descVal, E5.ι_descVal, E5.ι_descVal, E5.ι_descVal]
    rw [embedRow_outer_shift E5 v s,
        embedCol_along E5 u s 3, embedCol_along E5 u s (-3),
        embedCol_along E5 u s 1, embedCol_along E5 u s (-1)]
    simp only [E5.ι_neg, E5.ι_three, E5.ι_one]
    have hmain := reflectedPairDifference (embedRow E5 (rowsToPair E5 v)) (embedCol E5 u) (embedCol E5 s)
    rw [hmain]
    unfold embedCol norm5E
    grind only
  have hdiv : ∀ a : k, (15 : k) * (a / 15) = a := by
    intro a
    have hinv : (15 : k) * (15 : k)⁻¹ = 1 := Field.mul_inv_cancel h15
    have hdef : a / 15 = a * (15 : k)⁻¹ := Field.div_eq_mul_inv a 15
    rw [hdef]
    grind only
  have hmul :
      (15 : k) * (quinticSecondary E5 (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s 3) -
        quinticSecondary E5 (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s (-3)) -
        3 * (quinticSecondary E5 v ((quinticLines E5).along u s 1) -
             quinticSecondary E5 v ((quinticLines E5).along u s (-1))) -
        (-192 * norm5 E5 s)) = 0 := by
    unfold quinticSecondary
    have hexp :
        (15 : k) * (f (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s 3) / 15 -
          f (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s (-3)) / 15 -
          3 * (f v ((quinticLines E5).along u s 1) / 15 -
               f v ((quinticLines E5).along u s (-1)) / 15) -
          (-192 * norm5 E5 s)) =
        (15 * (f (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s 3) / 15) -
         15 * (f (fun i => v i + 8 * QRows E5 s i) ((quinticLines E5).along u s (-3)) / 15) -
         3 * (15 * (f v ((quinticLines E5).along u s 1) / 15) -
              15 * (f v ((quinticLines E5).along u s (-1)) / 15))) + 2880 * norm5 E5 s := by
      grind only
    change (15 : k) * (f _ _ / 15 - f _ _ / 15 - 3 * (f _ _ / 15 - f _ _ / 15) - (-192 * norm5 E5 s)) = 0
    rw [hexp, hdiv, hdiv, hdiv, hdiv, hf_diff]
    grind only
  rcases field_mul_eq_zero hmul with h15z | hzero
  · exact False.elim (h15 h15z)
  · grind only

/-- The complete `QuinticComposition.Kernel k` instantiated from `CyclicExt k 5`. -/
noncomputable def quinticFieldKernel (hchar : CharGt5 k) : Kernel k where
  col := quinticLines E5
  Q := QRows E5
  square := QRows E5
  cross := crossRows E5
  secondary := quinticSecondary E5
  norm := norm5 E5
  expand := QRows_expand E5
  crossZero := crossRows_zero E5
  reflected := quinticSecondary_reflected E5 hchar
  anisotropic := norm5_anisotropic E5

end QuinticKernelInstantiation

section ConcreteCoordinateSpaces

/-- Standard affine lines in `Fin D → k`. -/
def vecLines (k : Type) [CommRing k] (D : Nat) : Lines k where
  Point := Fin D → k
  Step := Fin D → k
  zero := fun _ => 0
  along x h j := fun i => x i + j * h i
  stationary x j := by
    funext i
    grind only

/-- Concrete ABBA-separation on `Fin D → k` with `Fin R → k` colors:
    any four-term progression `x + j • h` (`j = -3, -1, 1, 3`) whose mirrored
    pairs receive equal colors must have zero direction `h = 0`. -/
def SeparatesVec (D R : Nat) (k : Type) [CommRing k] (f : (Fin D → k) → (Fin R → k)) : Prop :=
  ∀ x h : Fin D → k,
    mirrors (fun j => f (fun i => x i + j * h i)) → h = fun _ => 0

/-- A free-last-coordinate coloring of `Fin (m + 1) → k` into `Fin (p + 1) → k`
    is simply a `QuinticComposition.Coloring k` whose underlying space is `vecLines k m`
    and whose primary palette is `Fin p → k`. -/
abbrev VecColoring (k : Type) [CommRing k] (m p : Nat) :=
  { c : Coloring k // c.space = vecLines k m ∧ c.Palette = (Fin p → k) }

/-- Convert a free-last coloring on `(Fin m → k) × k` into an ordinary vector
    coloring `(Fin (m + 1) → k) → (Fin (p + 1) → k)`. -/
def toVecMap {k : Type} [CommRing k] {m p : Nat}
    (primary : (Fin m → k) → (Fin p → k)) (offset : (Fin m → k) → k) :
    (Fin (m + 1) → k) → (Fin (p + 1) → k) :=
  fun z =>
    let x : Fin m → k := fun i => z ⟨i.val, by omega⟩
    let l : k := z ⟨m, by omega⟩
    fun r =>
      if hr : r.val < p then primary x ⟨r.val, hr⟩ else l + offset x

theorem separates_toVecMap {k : Type} [CommRing k] {m p : Nat}
    (primary : (Fin m → k) → (Fin p → k)) (offset : (Fin m → k) → k)
    (hsep : Separates (⟨vecLines k m, Fin p → k, primary, offset⟩ : Coloring k)) :
    SeparatesVec (m + 1) (p + 1) k (toVecMap primary offset) := by
  intro z h hm
  let x : Fin m → k := fun i => z ⟨i.val, by omega⟩
  let hx : Fin m → k := fun i => h ⟨i.val, by omega⟩
  let a : k := z ⟨m, by omega⟩
  let d : k := h ⟨m, by omega⟩
  have hprim : mirrors (fun j => primary ((vecLines k m).along x hx j)) := by
    constructor <;> funext r
    · have h1 := congrFun hm.1 ⟨r.val, by omega⟩
      simpa [toVecMap, vecLines, x, hx, r.is_lt] using h1
    · have h2 := congrFun hm.2 ⟨r.val, by omega⟩
      simpa [toVecMap, vecLines, x, hx, r.is_lt] using h2
  have hlast : mirrors (freeLast ((vecLines k m).along x hx) offset a d) := by
    constructor
    · have h1 := congrFun hm.1 ⟨p, by omega⟩
      have hn : ¬ (p < p) := by omega
      simpa [toVecMap, vecLines, freeLast, x, hx, a, d, hn] using h1
    · have h2 := congrFun hm.2 ⟨p, by omega⟩
      have hn : ¬ (p < p) := by omega
      simpa [toVecMap, vecLines, freeLast, x, hx, a, d, hn] using h2
  obtain ⟨hx0, hd0⟩ := hsep x hx a d hprim hlast
  funext i
  by_cases hi : i.val < m
  · have hval : hx ⟨i.val, hi⟩ = 0 := congrFun hx0 ⟨i.val, hi⟩
    have hiEq : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
    simpa [hx, hiEq] using hval
  · have hilt : i.val < m + 1 := i.is_lt
    have him : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [him]
    exact hd0

/-- Re-index any `Separates` coloring along linear coordinate bijections on
    its point space and palette. -/
theorem transport_separates {k : Type} [CommRing k]
    (c : Coloring k) (hsep : Separates c)
    {m p : Nat}
    (ptTo : (Fin m → k) → c.space.Point)
    (ptStepTo : (Fin m → k) → c.space.Step)
    (pt_along : ∀ x h j, c.space.along (ptTo x) (ptStepTo h) j = ptTo (fun i => x i + j * h i))
    (pt_zero : ∀ h, ptStepTo h = c.space.zero → h = fun _ => 0)
    (palTo : c.Palette → (Fin p → k))
    (palInj : ∀ u v, palTo u = palTo v → u = v) :
    Separates (⟨vecLines k m, Fin p → k,
      fun x => palTo (c.primaryPart (ptTo x)),
      fun x => c.offset (ptTo x)⟩ : Coloring k) := by
  intro (x : Fin m → k) (h : Fin m → k) a d hprim hlast
  have hprim' : mirrors (fun j => c.primaryPart (c.space.along (ptTo x) (ptStepTo h) j)) := by
    constructor
    · apply palInj; dsimp only; rw [pt_along x h (-3), pt_along x h 3]; exact hprim.1
    · apply palInj; dsimp only; rw [pt_along x h (-1), pt_along x h 1]; exact hprim.2
  have hlast' : mirrors (freeLast (c.space.along (ptTo x) (ptStepTo h)) c.offset a d) := by
    constructor
    · unfold freeLast; rw [pt_along x h (-3), pt_along x h 3]; exact hlast.1
    · unfold freeLast; rw [pt_along x h (-1), pt_along x h 1]; exact hlast.2
  obtain ⟨hs, hd⟩ := hsep (ptTo x) (ptStepTo h) a d hprim' hlast'
  exact ⟨pt_zero h hs, hd⟩

/-- Concrete coordinate version of the `(4, 1)` cubic seed (`m = 3, p = 0`). -/
theorem base_4_1_free {k : Type} [Field k] (E3 : CyclicExt k 3) (hchar : CharGt5 k) :
    ∃ (prim : (Fin 3 → k) → (Fin 0 → k)) (off : (Fin 3 → k) → k),
      Separates (⟨vecLines k 3, Fin 0 → k, prim, off⟩ : Coloring k) := by
  refine ⟨fun _ => Fin.elim0, fun v => norm3 E3 (E3.ofCoord v), ?_⟩
  have hsep := cubicFieldSeed_separates E3 hchar
  have htr := transport_separates (cubicFieldSeed E3) hsep
    (m := 3) (p := 0)
    (ptTo := E3.ofCoord)
    (ptStepTo := E3.ofCoord)
    (pt_along := fun x h j => by
      change E3.ofCoord x + E3.ι j * E3.ofCoord h = E3.ofCoord (fun i => x i + j * h i)
      rw [E3.ofCoord_add, E3.ofCoord_smul])
    (pt_zero := fun h hz => by
      have h1 := congrArg E3.toCoord hz
      change E3.toCoord (E3.ofCoord h) = E3.toCoord 0 at h1
      rw [E3.right_inv, E3.toCoord_zero] at h1
      exact h1)
    (palTo := fun _ => Fin.elim0)
    (palInj := fun _ _ _ => rfl)
  exact htr

private theorem mul_add_lt_mul {a b c d : Nat} (ha : a < b) (hc : c < d) :
    a * d + c < b * d := by
  have h1 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Concrete coordinate version of 10-fold quintic composition on arbitrary
    homogeneous children `(m, p) ↦ (10*(m+1) + 5, 10*p + 10)`, i.e.
    `(D, R) ↦ (10*D + 6, 10*R + 1)`. -/
theorem step_10D_plus_6_free {k : Type} [Field k] (E5 : CyclicExt k 5) (hchar : CharGt5 k)
    {m p : Nat}
    (prim : (Fin m → k) → (Fin p → k)) (off : (Fin m → k) → k)
    (hsep : Separates (⟨vecLines k m, Fin p → k, prim, off⟩ : Coloring k)) :
    ∃ (prim' : (Fin (10 * (m + 1) + 5) → k) → (Fin (10 * p + 10) → k))
      (off' : (Fin (10 * (m + 1) + 5) → k) → k),
      Separates (⟨vecLines k (10 * (m + 1) + 5), Fin (10 * p + 10) → k, prim', off'⟩ : Coloring k) := by
  let child : Coloring k := ⟨vecLines k m, Fin p → k, prim, off⟩
  let K : Kernel k := quinticFieldKernel E5 hchar
  let comp : Coloring k := compose K (fun _ : Fin 10 => child)
  have hcomp : Separates comp := composeSeparates K (charGt5_regular192 hchar) _ (fun _ => hsep)
  let D := m + 1
  -- Unpack `Fin (10 * D + 5) → k` into 10 copies of `(Fin m → k) × k` plus `E5.E`.
  let ptTo (v : Fin (10 * D + 5) → k) : comp.space.Point :=
    (fun i : Fin 10 =>
      (fun j : Fin m => v ⟨i.val * D + j.val, by
          have := mul_add_lt_mul i.is_lt (show j.val < D by omega)
          omega⟩,
       v ⟨i.val * D + m, by
          have := mul_add_lt_mul i.is_lt (show m < D by omega)
          omega⟩),
     E5.ofCoord (fun t : Fin 5 => v ⟨10 * D + t.val, by omega⟩))
  let ptStepTo : (Fin (10 * D + 5) → k) → comp.space.Step := ptTo
  -- Pack `((Fin 10 → (Fin p → k)) × (Fin 10 → k))` into `Fin (10 * p + 10) → k`.
  let palTo (q : comp.Palette) : Fin (10 * p + 10) → k :=
    fun r =>
      if hr : r.val < 10 * p then
        q.1 ⟨r.val / p, by
          have hp : 0 < p := by omega
          exact Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨r.val % p, Nat.mod_lt r.val (by omega)⟩
      else
        q.2 ⟨r.val - 10 * p, by omega⟩
  refine ⟨fun x => palTo (comp.primaryPart (ptTo x)), fun x => comp.offset (ptTo x), ?_⟩
  apply transport_separates comp hcomp ptTo ptStepTo
  · intro x h j
    apply Prod.ext
    · funext i
      apply Prod.ext
      · funext r; rfl
      · rfl
    · change E5.ofCoord _ + E5.ι j * E5.ofCoord _ = E5.ofCoord _
      rw [E5.ofCoord_add, E5.ofCoord_smul]
  · intro h hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    funext idx
    by_cases hlt : idx.val < 10 * D
    · have hD : 0 < D := by omega
      let q := idx.val / D
      let rem := idx.val % D
      have hq : q < 10 := Nat.div_lt_of_lt_mul (by omega)
      have hrem : rem < D := Nat.mod_lt idx.val hD
      have hdm : D * q + rem = idx.val := Nat.div_add_mod idx.val D
      have hdm' : q * D + rem = idx.val := by rw [Nat.mul_comm]; exact hdm
      have hidx : idx = ⟨q * D + rem, by have := idx.is_lt; omega⟩ := Fin.ext hdm'.symm
      have hi := congrFun h1 ⟨q, hq⟩
      by_cases hrm : rem < m
      · have hfst : h ⟨q * D + rem, by
            have := mul_add_lt_mul hq (show rem < D by omega); omega⟩ = 0 :=
          congrFun (congrArg Prod.fst hi) ⟨rem, hrm⟩
        rw [hidx]
        exact hfst
      · have hrmEq : rem = m := by omega
        have hsnd : h ⟨q * D + m, by
            have := mul_add_lt_mul hq (show m < D by omega); omega⟩ = 0 :=
          congrArg Prod.snd hi
        rw [hidx]
        simp only [hrmEq]
        exact hsnd
    · have h5 := congrArg E5.toCoord h2
      change E5.toCoord (E5.ofCoord _) = E5.toCoord 0 at h5
      rw [E5.right_inv, E5.toCoord_zero] at h5
      have ht : idx.val - 10 * D < 5 := by have := idx.is_lt; omega
      have h5i := congrFun h5 ⟨idx.val - 10 * D, ht⟩
      have hidx : idx = ⟨10 * D + (idx.val - 10 * D), by have := idx.is_lt; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact h5i
  · intro u v huv
    apply Prod.ext
    · funext i r
      have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.is_lt
      have hpos : i.val * p + r.val < 10 * p := mul_add_lt_mul i.is_lt r.is_lt
      have hval := congrFun huv ⟨i.val * p + r.val, by omega⟩
      dsimp only [palTo] at hval
      simp only [hpos, dite_true] at hval
      have hdiv : (i.val * p + r.val) / p = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt r.is_lt, Nat.add_zero]
      have hmod : (i.val * p + r.val) % p = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.is_lt]
      have heq1 : (⟨(i.val * p + r.val) / p, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 10) = i := Fin.ext hdiv
      have heq2 : (⟨(i.val * p + r.val) % p, Nat.mod_lt _ hp⟩ : Fin p) = r := Fin.ext hmod
      rw [heq1, heq2] at hval
      exact hval
    · funext i
      have hnot : ¬ (10 * p + i.val < 10 * p) := by omega
      have hval := congrFun huv ⟨10 * p + i.val, by omega⟩
      dsimp only [palTo] at hval
      simp only [hnot, dite_false] at hval
      have heq : (⟨10 * p + i.val - 10 * p, by omega⟩ : Fin 10) = i := Fin.ext (by dsimp only; omega)
      simpa [heq] using hval

/-- Dimension sequences for the iterated quintic lift `(4, 1) ↦ (10D + 6, 10R + 1)`. -/
def iterM : Nat → Nat
  | 0 => 3
  | j + 1 => 10 * (iterM j + 1) + 5

def iterP : Nat → Nat
  | 0 => 0
  | j + 1 => 10 * iterP j + 10

def iterD (j : Nat) : Nat := iterM j + 1
def iterR (j : Nat) : Nat := iterP j + 1

theorem iterD_succ (j : Nat) : iterD (j + 1) = 10 * iterD j + 6 := by
  simp only [iterD, iterM]

theorem iterR_succ (j : Nat) : iterR (j + 1) = 10 * iterR j + 1 := by
  simp only [iterR, iterP]
  omega

theorem iterD_closed (j : Nat) : 3 * iterD j + 2 = 14 * 10 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iterD_succ, Nat.pow_succ]
      have hmul : 14 * (10 ^ j * 10) = 10 * (14 * 10 ^ j) := by
        rw [Nat.mul_comm (10 ^ j) 10, ← Nat.mul_assoc, Nat.mul_comm 14 10, Nat.mul_assoc]
      rw [hmul]
      omega

theorem iterR_closed (j : Nat) : 9 * iterR j + 1 = 10 ^ (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iterR_succ, Nat.pow_succ]
      have hmul : 10 ^ (j + 1) * 10 = 10 * 10 ^ (j + 1) := Nat.mul_comm _ _
      rw [hmul]
      omega

/-- Exact 5/21 invariant `21 * R_j = 5 * D_j + 1`, so `R_j / D_j = 5/21 + 1/(21 * D_j) → 5/21`. -/
theorem iter_five_over_twenty_one (j : Nat) : 21 * iterR j = 5 * iterD j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iterR_succ, iterD_succ]
      omega

theorem quintic_iterated_free {k : Type} [Field k]
    (E3 : CyclicExt k 3) (E5 : CyclicExt k 5) (hchar : CharGt5 k) :
    ∀ j : Nat, ∃ (prim : (Fin (iterM j) → k) → (Fin (iterP j) → k)) (off : (Fin (iterM j) → k) → k),
      Separates (⟨vecLines k (iterM j), Fin (iterP j) → k, prim, off⟩ : Coloring k)
  | 0 => base_4_1_free E3 hchar
  | j + 1 => by
      obtain ⟨prim, off, hsep⟩ := quintic_iterated_free E3 E5 hchar j
      exact step_10D_plus_6_free E5 hchar prim off hsep

/-- End-to-End Theorem for `jsp158-quintic-iteration`:
    For every layer `j : Nat`, over any field `k` of characteristic > 5 with
    degree-3 and degree-5 cyclic extensions, there exists an ABBA-free coloring
    `(Fin (iterD j) → k) → (Fin (iterR j) → k)` with `21 * iterR j = 5 * iterD j + 1`. -/
theorem quintic_iterated_tower {k : Type} [Field k]
    (E3 : CyclicExt k 3) (E5 : CyclicExt k 5) (hchar : CharGt5 k) (j : Nat) :
    ∃ f : (Fin (iterD j) → k) → (Fin (iterR j) → k), SeparatesVec (iterD j) (iterR j) k f := by
  obtain ⟨prim, off, hsep⟩ := quintic_iterated_free E3 E5 hchar j
  exact ⟨toVecMap prim off, separates_toVecMap prim off hsep⟩

/-- End-to-End Theorem for `jsp158-quintic-46`:
    Layer `j = 1` gives an explicit ABBA-free coloring `(Fin 46 → k) → (Fin 11 → k)`. -/
theorem quintic_46_11 {k : Type} [Field k]
    (E3 : CyclicExt k 3) (E5 : CyclicExt k 5) (hchar : CharGt5 k) :
    ∃ f : (Fin 46 → k) → (Fin 11 → k), SeparatesVec 46 11 k f :=
  quintic_iterated_tower E3 E5 hchar 1

/-- Comb composition step: one old branch `(m, p)` + nine `(4, 1)` cubic seeds
    gives `(m + 42, p + 10)`, i.e. `(D, R) ↦ (D + 42, R + 10)`. -/
theorem comb_step_free {k : Type} [Field k]
    (E3 : CyclicExt k 3) (E5 : CyclicExt k 5) (hchar : CharGt5 k)
    {m p : Nat}
    (prim : (Fin m → k) → (Fin p → k)) (off : (Fin m → k) → k)
    (hsep : Separates (⟨vecLines k m, Fin p → k, prim, off⟩ : Coloring k)) :
    ∃ (prim' : (Fin (m + 42) → k) → (Fin (p + 10) → k))
      (off' : (Fin (m + 42) → k) → k),
      Separates (⟨vecLines k (m + 42), Fin (p + 10) → k, prim', off'⟩ : Coloring k) := by
  obtain ⟨sprim, soff, hssep⟩ := base_4_1_free E3 hchar
  let oldChild : Coloring k := ⟨vecLines k m, Fin p → k, prim, off⟩
  let seedChild : Coloring k := ⟨vecLines k 3, Fin 0 → k, sprim, soff⟩
  let children : Fin 10 → Coloring k
    | ⟨0, _⟩ => oldChild
    | ⟨_ + 1, _⟩ => seedChild
  let K : Kernel k := quinticFieldKernel E5 hchar
  let comp : Coloring k := compose K children
  have hcomp : Separates comp := by
    apply composeSeparates K (charGt5_regular192 hchar) children
    intro i
    match i with
    | ⟨0, _⟩ => exact hsep
    | ⟨_ + 1, _⟩ => exact hssep
  let D := m + 1
  -- Layout of `Fin (m + 42) = Fin (D + 36 + 5)`:
  --   [0, m)        : oldChild.space.Point
  --   m             : oldChild last scalar
  --   D + 4*b + ..  : 9 cubic seeds (b = 0..8, each 3 + 1 = 4 coords)
  --   D + 36..D+40  : E5.E (5 coords)
  let ptTo (v : Fin (m + 42) → k) : comp.space.Point :=
    (fun i : Fin 10 =>
      match i with
      | ⟨0, _⟩ =>
          ((fun j : Fin m => v ⟨j.val, by omega⟩, v ⟨m, by omega⟩) : (Fin m → k) × k)
      | ⟨b + 1, hb⟩ =>
          ((fun j : Fin 3 => v ⟨D + 4 * b + j.val, by omega⟩,
            v ⟨D + 4 * b + 3, by omega⟩) : (Fin 3 → k) × k),
     E5.ofCoord (fun t : Fin 5 => v ⟨D + 36 + t.val, by omega⟩))
  let ptStepTo (v : Fin (m + 42) → k) : comp.space.Step :=
    (fun i : Fin 10 =>
      match i with
      | ⟨0, _⟩ =>
          ((fun j : Fin m => v ⟨j.val, by omega⟩, v ⟨m, by omega⟩) : (Fin m → k) × k)
      | ⟨b + 1, hb⟩ =>
          ((fun j : Fin 3 => v ⟨D + 4 * b + j.val, by omega⟩,
            v ⟨D + 4 * b + 3, by omega⟩) : (Fin 3 → k) × k),
     E5.ofCoord (fun t : Fin 5 => v ⟨D + 36 + t.val, by omega⟩))
  let palTo (q : comp.Palette) : Fin (p + 10) → k :=
    fun r =>
      if hr : r.val < p then
        q.1 ⟨0, by omega⟩ ⟨r.val, hr⟩
      else
        q.2 ⟨r.val - p, by omega⟩
  refine ⟨fun x => palTo (comp.primaryPart (ptTo x)), fun x => comp.offset (ptTo x), ?_⟩
  apply transport_separates comp hcomp ptTo ptStepTo
  · intro x h j
    apply Prod.ext
    · funext i
      match i with
      | ⟨0, _⟩ =>
          apply Prod.ext
          · funext r; rfl
          · rfl
      | ⟨b + 1, hb⟩ =>
          apply Prod.ext
          · funext r; rfl
          · rfl
    · change E5.ofCoord _ + E5.ι j * E5.ofCoord _ = E5.ofCoord _
      rw [E5.ofCoord_add, E5.ofCoord_smul]
  · intro h hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    funext idx
    by_cases hlt0 : idx.val < D
    · have hi0 := congrFun h1 ⟨0, by omega⟩
      by_cases hltm : idx.val < m
      · have hval : h ⟨idx.val, by omega⟩ = 0 := congrFun (congrArg Prod.fst hi0) ⟨idx.val, hltm⟩
        exact hval
      · have hilt : idx.val < m + 42 := idx.is_lt
        have him : idx = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [him]
        exact congrArg Prod.snd hi0
    · by_cases hlt1 : idx.val < D + 36
      · let off := idx.val - D
        let blk := off / 4
        let rem := off % 4
        have hblk : blk < 9 := Nat.div_lt_of_lt_mul (by omega)
        have hrem : rem < 4 := Nat.mod_lt off (by omega)
        have hii := congrFun h1 ⟨blk + 1, by omega⟩
        have hdm : 4 * blk + rem = off := Nat.div_add_mod off 4
        have hilt : idx.val < m + 42 := idx.is_lt
        have hidx : idx = ⟨D + 4 * blk + rem, by omega⟩ := Fin.ext (by dsimp only; omega)
        by_cases hr3 : rem < 3
        · have hval : h ⟨D + 4 * blk + rem, by omega⟩ = 0 :=
            congrFun (congrArg Prod.fst hii) ⟨rem, hr3⟩
          rw [hidx]
          exact hval
        · have hrEq : rem = 3 := by omega
          have hsnd : h ⟨D + 4 * blk + 3, by omega⟩ = 0 := congrArg Prod.snd hii
          rw [hidx]
          simp only [hrEq]
          exact hsnd
      · have h5 := congrArg E5.toCoord h2
        change E5.toCoord (E5.ofCoord _) = E5.toCoord 0 at h5
        rw [E5.right_inv, E5.toCoord_zero] at h5
        have ht : idx.val - (D + 36) < 5 := by have := idx.is_lt; omega
        have h5i := congrFun h5 ⟨idx.val - (D + 36), ht⟩
        have hidx : idx = ⟨D + 36 + (idx.val - (D + 36)), by have := idx.is_lt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact h5i
  · intro u v huv
    apply Prod.ext
    · funext i
      match i with
      | ⟨0, _⟩ =>
          funext r
          have hval := congrFun huv ⟨r.val, by omega⟩
          dsimp only [palTo] at hval
          simp only [r.is_lt, dite_true] at hval
          exact hval
      | ⟨b + 1, hb⟩ =>
          funext r
          exact Fin.elim0 r
    · funext i
      have hnot : ¬ (p + i.val < p) := by omega
      have hval := congrFun huv ⟨p + i.val, by omega⟩
      dsimp only [palTo] at hval
      simp only [hnot, dite_false] at hval
      have heq : (⟨p + i.val - p, by omega⟩ : Fin 10) = i := Fin.ext (by dsimp only; omega)
      simpa [heq] using hval

theorem quintic_comb_free {k : Type} [Field k]
    (E3 : CyclicExt k 3) (E5 : CyclicExt k 5) (hchar : CharGt5 k) :
    ∀ m : Nat, ∃ (prim : (Fin (42 * m + 3) → k) → (Fin (10 * m) → k))
      (off : (Fin (42 * m + 3) → k) → k),
      Separates (⟨vecLines k (42 * m + 3), Fin (10 * m) → k, prim, off⟩ : Coloring k)
  | 0 => base_4_1_free E3 hchar
  | m + 1 => by
      obtain ⟨prim, off, hsep⟩ := quintic_comb_free E3 E5 hchar m
      have hnext := comb_step_free E3 E5 hchar prim off hsep
      have hm : 42 * (m + 1) + 3 = (42 * m + 3) + 42 := by omega
      have hp : 10 * (m + 1) = 10 * m + 10 := by omega
      rw [hm, hp]
      exact hnext

/-- End-to-End Comb Family Theorem: for every `m : Nat`, there exists an explicit
    ABBA-free coloring `(Fin (42 * m + 4) → k) → (Fin (10 * m + 1) → k)`. -/
theorem quintic_comb_family {k : Type} [Field k]
    (E3 : CyclicExt k 3) (E5 : CyclicExt k 5) (hchar : CharGt5 k) (m : Nat) :
    ∃ f : (Fin (42 * m + 4) → k) → (Fin (10 * m + 1) → k),
      SeparatesVec (42 * m + 4) (10 * m + 1) k f := by
  obtain ⟨prim, off, hsep⟩ := quintic_comb_free E3 E5 hchar m
  exact ⟨toVecMap prim off, separates_toVecMap prim off hsep⟩

end ConcreteCoordinateSpaces

#print axioms fifteenSecondary_fixed
#print axioms quinticSecondary_reflected
#print axioms quintic_46_11
#print axioms quintic_iterated_tower
#print axioms quintic_comb_family
#print axioms iter_five_over_twenty_one

end PathWeaverFormal.QuinticIterationEndToEnd
