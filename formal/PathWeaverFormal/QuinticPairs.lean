import Init.Grind.Ring.Field

namespace PathWeaverFormal.QuinticPairs

open Lean.Grind

/-- The five slots, in the order of the five conjugates of a column. -/
structure Column (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R

/-- One independent row coordinate for each unordered pair of distinct slots. -/
structure Row (R : Type) where
  x01 : R
  x02 : R
  x03 : R
  x04 : R
  x12 : R
  x13 : R
  x14 : R
  x23 : R
  x24 : R
  x34 : R

variable {R : Type} [CommRing R]

def along (k s : Column R) (j : R) : Column R :=
  ⟨k.x0 + j*s.x0, k.x1 + j*s.x1, k.x2 + j*s.x2, k.x3 + j*s.x3, k.x4 + j*s.x4⟩

def outer (v : Row R) (s : Column R) : Row R :=
  ⟨v.x01 + 8*s.x0*s.x1, v.x02 + 8*s.x0*s.x2, v.x03 + 8*s.x0*s.x3, v.x04 + 8*s.x0*s.x4,
   v.x12 + 8*s.x1*s.x2, v.x13 + 8*s.x1*s.x3, v.x14 + 8*s.x1*s.x4,
   v.x23 + 8*s.x2*s.x3, v.x24 + 8*s.x2*s.x4, v.x34 + 8*s.x3*s.x4⟩

/-- Fifteen times the secondary polynomial. The first five summands group the
three pairings that leave each singleton unused. The following ten terms use
one row coordinate and the three column coordinates on its complement. -/
def fifteenSecondary (v : Row R) (t : Column R) : R :=
  (v.x12*v.x34 + v.x13*v.x24 + v.x14*v.x23)*t.x0 +
  (v.x02*v.x34 + v.x03*v.x24 + v.x04*v.x23)*t.x1 +
  (v.x01*v.x34 + v.x03*v.x14 + v.x04*v.x13)*t.x2 +
  (v.x01*v.x24 + v.x02*v.x14 + v.x04*v.x12)*t.x3 +
  (v.x01*v.x23 + v.x02*v.x13 + v.x03*v.x12)*t.x4 -
  3 * (v.x01*t.x2*t.x3*t.x4 + v.x02*t.x1*t.x3*t.x4 + v.x03*t.x1*t.x2*t.x4 +
       v.x04*t.x1*t.x2*t.x3 + v.x12*t.x0*t.x3*t.x4 + v.x13*t.x0*t.x2*t.x4 +
       v.x14*t.x0*t.x2*t.x3 + v.x23*t.x0*t.x1*t.x4 + v.x24*t.x0*t.x1*t.x3 +
       v.x34*t.x0*t.x1*t.x2) +
  9*t.x0*t.x1*t.x2*t.x3*t.x4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The two reflected pairs of the actual ten-coordinate row polynomial.
The identity holds integrally, before any finite-field specialization. -/
theorem reflectedPairDifference (v : Row R) (k s : Column R) :
    fifteenSecondary (outer v s) (along k s 3) - fifteenSecondary (outer v s) (along k s (-3)) -
      3 * (fifteenSecondary v (along k s 1) - fifteenSecondary v (along k s (-1))) =
      -2880*s.x0*s.x1*s.x2*s.x3*s.x4 := by
  simp only [fifteenSecondary, outer, along]
  grind only

#print axioms reflectedPairDifference

end PathWeaverFormal.QuinticPairs
