import PathWeaverFormal.QuinticLift

namespace PathWeaverFormal.QuinticComposition

open Lean.Grind PathWeaverFormal.QuinticLift

variable {R : Type} [CommRing R]

/-- Affine lines are supplied by the coordinate model. Only stationarity of
    a line with zero direction is needed here. -/
structure Lines (R : Type) where
  Point : Type
  Step : Type
  zero : Step
  along : Point → Step → R → Point
  stationary : ∀ x j, along x zero j = x

/-- The full input is (x, l), and the full output is (primaryPart x, l + offset x). -/
structure Coloring (R : Type) where
  space : Lines R
  Palette : Type
  primaryPart : space.Point → Palette
  offset : space.Point → R

def Separates (c : Coloring R) : Prop :=
  ∀ x h a d, mirrors (fun j => c.primaryPart (c.space.along x h j)) →
    mirrors (freeLast (c.space.along x h) c.offset a d) → h = c.space.zero ∧ d = 0

/-- The regularity of 192 also permits cancellation of its divisors 48 and 2. -/
def Regular192 (R : Type) [CommRing R] : Prop := ∀ z : R, 192 * z = 0 → z = 0

private theorem zeroScalarSlope (reg : Regular192 R) (a d b : R)
    (inner : a + (-1) * d + b = a + 1 * d + b) : d = 0 := by
  apply reg
  grind only

private theorem stationaryLastSlope (c : Coloring R) (reg : Regular192 R)
    (x : c.space.Point) (a d : R)
    (last : mirrors (freeLast (c.space.along x c.space.zero) c.offset a d)) : d = 0 := by
  have inner := last.2
  unfold freeLast at inner
  rw [c.space.stationary x (-1), c.space.stationary x 1] at inner
  exact zeroScalarSlope reg a d _ inner

abbrev Rows (R : Type) := Fin 10 → R

/-- In the application the column is the quintic extension. The coordinates
    of Q and cross are already expressed in the chosen basis of the ten rows. -/
structure Kernel (R : Type) [CommRing R] where
  col : Lines R
  Q : col.Point → Rows R
  square : col.Step → Rows R
  cross : col.Point → col.Step → Rows R
  secondary : Rows R → col.Point → R
  norm : col.Step → R
  expand : ∀ k s j i, Q (col.along k s j) i = Q k i + j * cross k s i + j^2 * square s i
  crossZero : ∀ k i, cross k col.zero i = 0
  reflected : ∀ v k s,
    secondary (fun i => v i + 8 * square s i) (col.along k s 3) -
      secondary (fun i => v i + 8 * square s i) (col.along k s (-3)) -
      3 * (secondary v (col.along k s 1) - secondary v (col.along k s (-1))) =
      -192 * norm s
  anisotropic : ∀ s, norm s = 0 → s = col.zero

private def nodeSpace (K : Kernel R) (c : Fin 10 → Coloring R) : Lines R where
  Point := ((i : Fin 10) → (c i).space.Point × R) × K.col.Point
  Step := ((i : Fin 10) → (c i).space.Step × R) × K.col.Step
  zero := (fun i => ((c i).space.zero, 0), K.col.zero)
  along x h j :=
    (fun i => ((c i).space.along (x.1 i).1 (h.1 i).1 j, (x.1 i).2 + j * (h.1 i).2),
      K.col.along x.2 h.2 j)
  stationary x j := by
    apply Prod.ext
    · funext i
      apply Prod.ext
      · exact (c i).space.stationary _ _
      · change (x.1 i).2 + j * 0 = (x.1 i).2
        grind only
    · exact K.col.stationary _ _

private def nodeRows (K : Kernel R) (c : Fin 10 → Coloring R)
    (x : (nodeSpace K c).Point) : Rows R :=
  fun i => (x.1 i).2 + (c i).offset (x.1 i).1 + K.Q x.2 i

/-- Ten independent old inputs, a new column, and a new free scalar input. -/
def compose (K : Kernel R) (c : Fin 10 → Coloring R) : Coloring R where
  space := nodeSpace K c
  Palette := ((i : Fin 10) → (c i).Palette) × Rows R
  primaryPart x := (fun i => (c i).primaryPart (x.1 i).1, nodeRows K c x)
  offset x := K.secondary (nodeRows K c x) x.2

private theorem mirrorsMap {A B : Type} {f : R → A} (g : A → B) (h : mirrors f) :
    mirrors (fun j => g (f j)) :=
  ⟨congrArg g h.1, congrArg g h.2⟩

theorem composeSeparates (K : Kernel R) (reg : Regular192 R) (c : Fin 10 → Coloring R)
    (old : ∀ i, Separates (c i)) : Separates (compose K c) := by
  intro x h a d primary last
  let xs (i : Fin 10) := (c i).space.along (x.1 i).1 (h.1 i).1
  let row := fun j => nodeRows K c ((nodeSpace K c).along x h j)
  have rowMirrors : mirrors row := mirrorsMap Prod.snd primary
  have rowFormula (j : R) (i : Fin 10) :
      row j i = liftedRow (xs i) (c i).offset (x.1 i).2 (h.1 i).2
        (K.Q x.2 i) (K.cross x.2 h.2 i) (K.square h.2 i) j := by
    change (x.1 i).2 + j * (h.1 i).2 + (c i).offset (xs i j) +
      K.Q (K.col.along x.2 h.2 j) i = _
    rw [K.expand]
    unfold liftedRow freeLast
    grind only
  have child (i : Fin 10) :
      (h.1 i).1 = (c i).space.zero ∧ (h.1 i).2 + K.cross x.2 h.2 i = 0 ∧
      row 3 i = row 1 i + 8 * K.square h.2 i := by
    have primaryPart : mirrors (fun j => (c i).primaryPart (xs i j)) :=
      mirrorsMap (fun p => p.1 i) primary
    have corrected : mirrors (freeLast (xs i) (c i).offset (x.1 i).2
        ((h.1 i).2 + K.cross x.2 h.2 i)) := by
      have out := congrFun rowMirrors.1 i
      have inn := congrFun rowMirrors.2 i
      simp only [rowFormula] at out inn
      unfold liftedRow freeLast at out inn
      constructor <;> unfold freeLast <;> grind only
    obtain ⟨hx, hd⟩ := old i _ _ _ _ primaryPart corrected
    refine ⟨hx, hd, ?_⟩
    have same : xs i 3 = xs i 1 := by
      unfold xs
      rw [hx, (c i).space.stationary, (c i).space.stationary]
    rw [rowFormula, rowFormula]
    unfold liftedRow freeLast
    rw [same]
    grind only
  let g := fun j => K.secondary (row j) (K.col.along x.2 h.2 j)
  have diff := freeLastCancelsInDifference g a d last
  have outer : row 3 = fun i => row 1 i + 8 * K.square h.2 i :=
    funext (fun i => (child i).2.2)
  unfold g at diff
  rw [rowMirrors.1, rowMirrors.2, outer, K.reflected] at diff
  have hn : K.norm h.2 = 0 := by
    apply reg
    grind only
  have hs := K.anisotropic h.2 hn
  have fixedDir : h = (nodeSpace K c).zero := by
    apply Prod.ext
    · funext i
      apply Prod.ext
      · exact (child i).1
      · have hd := (child i).2.1
        rw [hs, K.crossZero] at hd
        change (h.1 i).2 = 0
        grind only
    · exact hs
  refine ⟨fixedDir, ?_⟩
  subst h
  exact stationaryLastSlope (compose K c) reg x a d last

/-- Cubic norm input: the norm restricted to a line is cubic with prescribed
    leading coefficient. The lower two coefficients may depend on the line. -/
def cubicSeed (S : Lines R) (norm : S.Point → R) : Coloring R :=
  ⟨S, Unit, fun _ => (), norm⟩

theorem cubicSeedSeparates (S : Lines R) (norm : S.Point → R) (leading : S.Step → R)
    (line : ∀ x h, ∃ b c : R, ∀ j, norm (S.along x h j) = primaryLine (norm x) b c (leading h) j)
    (anisotropic : ∀ h, leading h = 0 → h = S.zero) (reg : Regular192 R) :
    Separates (cubicSeed S norm) := by
  intro x h a d _ last
  obtain ⟨b, c, expansion⟩ := line x h
  have diff := freeLastCancelsInDifference (fun j => norm (S.along x h j)) a d last
  simp only [expansion] at diff
  rw [primaryDifference] at diff
  have hl : leading h = 0 := by
    apply reg
    grind only
  have hs := anisotropic h hl
  refine ⟨hs, ?_⟩
  subst h
  exact stationaryLastSlope (cubicSeed S norm) reg x a d last

/-- One old branch and nine cubic seeds at each node. -/
def comb (K : Kernel R) (seed : Coloring R) : Nat → Coloring R
  | 0 => seed
  | n + 1 => compose K (fun i => if i = 0 then comb K seed n else seed)

theorem combSeparates (K : Kernel R) (seed : Coloring R) (reg : Regular192 R)
    (base : Separates seed) (n : Nat) : Separates (comb K seed n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    apply composeSeparates K reg
    intro i
    split
    · exact ih
    · exact base

/-- Dimension arithmetic for nine four-input, one-output seeds and one old
    branch. Each parent adds five column coordinates and one free coordinate.
    This statement is separate from the field-coordinate realization. -/
theorem combDimensions (D C : Nat → Nat) (inputZero : D 0 = 4) (outputZero : C 0 = 1)
    (inputNext : ∀ n, D (n + 1) = D n + 9 * 4 + 5 + 1)
    (outputNext : ∀ n, C (n + 1) = C n + 9 * 1 + 1) (n : Nat) :
    D n = 42 * n + 4 ∧ C n = 10 * n + 1 := by
  induction n with
  | zero => exact ⟨inputZero, outputZero⟩
  | succ n ih =>
    have di := inputNext n
    have co := outputNext n
    omega

#print axioms composeSeparates
#print axioms cubicSeedSeparates
#print axioms combSeparates
#print axioms combDimensions

end PathWeaverFormal.QuinticComposition
