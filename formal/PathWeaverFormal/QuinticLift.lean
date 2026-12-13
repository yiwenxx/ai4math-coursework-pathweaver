import Init.Grind.Ring.Field

namespace PathWeaverFormal.QuinticLift

open Lean.Grind

variable {R : Type} [CommRing R]

/-- Five times the secondary polynomial, so that the identity is integral. -/
def secondary (v t : R) : R := 5*v^2*t - 10*v*t^3 + 3*t^5

/-- This is an identity in any commutative ring. In the symmetric algebra,
take v of degree two and k,s of degree one before applying the norm functional. -/
theorem secondaryDifference (v k s : R) :
    secondary (v+8*s^2) (k+3*s) - secondary (v+8*s^2) (k-3*s)
      - 3*(secondary v (k+s) - secondary v (k-s)) = -960*s^5 := by
  unfold secondary
  grind only

def primaryLine (a b c e t : R) : R := a + b*t + c*t^2 + e*t^3

/-- The mirrored four-point difference isolates the cubic coefficient. -/
theorem primaryDifference (a b c e : R) :
    primaryLine a b c e 3 - primaryLine a b c e (-3)
      - 3*(primaryLine a b c e 1 - primaryLine a b c e (-1)) = 48*e := by
  unfold primaryLine
  grind only

/-- With zero odd coefficients, the two common rows differ by eight squares. -/
theorem outerRow (a c : R) :
    primaryLine a 0 c 0 3 = primaryLine a 0 c 0 1 + 8*c := by
  unfold primaryLine
  grind only

/-- The two reflected pairs have matching values along the centered four points. -/
def mirrors {X : Type} (x : R → X) : Prop :=
  x (-3) = x 3 ∧ x (-1) = x 1

def constantFour {X : Type} (x : R → X) : Prop :=
  x (-3) = x (-1) ∧ x (-1) = x 1 ∧ x 1 = x 3

/-- On a fixed input line, the old last coordinate is free and affine in j. -/
def freeLast {X : Type} (x : R → X) (f : X → R) (a d j : R) : R :=
  a + j*d + f (x j)

/-- The restriction of the added quadratic term to the same four points. -/
def liftedRow {X : Type} (x : R → X) (f : X → R)
    (a d offset cross square j : R) : R :=
  freeLast x f a d j + offset + j*cross + j^2*square

/-- Assuming the old coloring separates this line for every last-coordinate
slope, reflected agreement in the new primary colors kills the old direction
with corrected slope d + cross and leaves an outer-to-inner shift of 8*square.
In the norm construction cross = 2[k*s] and square = [s^2]. -/
theorem absorbQuadraticAlongLine {X C : Type} (x : R → X) (P : X → C) (f : X → R)
    (a d offset cross square : R)
    (old : ∀ h : R, mirrors (fun j => P (x j)) → mirrors (freeLast x f a h) →
      constantFour x ∧ h = 0)
    (primary : mirrors (fun j => P (x j)))
    (rows : mirrors (liftedRow x f a d offset cross square)) :
    constantFour x ∧ d + cross = 0 ∧
      liftedRow x f a d offset cross square 3 =
        liftedRow x f a d offset cross square 1 + 8*square := by
  obtain ⟨outer, inner⟩ := rows
  unfold liftedRow freeLast at outer inner
  have adjusted : mirrors (freeLast x f a (d + cross)) := by
    constructor <;> unfold freeLast <;> grind only
  obtain ⟨hx, hd⟩ := old (d + cross) primary adjusted
  refine ⟨hx, hd, ?_⟩
  have h13 := hx.2.2
  unfold liftedRow freeLast
  rw [← h13]
  grind only

/-- Applied in the scalar output ring, independently of the old row ring:
the new affine variable contributes zero to the reflected third difference. -/
theorem freeLastCancelsInDifference (g : R → R) (a d : R)
    (reflected : mirrors (fun j => a + j*d + g j)) :
    g 3 - g (-3) - 3*(g 1 - g (-1)) = 0 := by
  obtain ⟨outer, inner⟩ := reflected
  grind only

end PathWeaverFormal.QuinticLift
