import Init.Grind.Ring.Field

namespace PathWeaverFormal.WindowEnergySecant

open Lean.Grind

/-- Cross-multiplying the two secants of a squared affine coordinate removes the center.
    The surviving factor is the difference of the endpoint index sums. -/
theorem squareSecantDifference {R : Type} [CommRing R] (x h i j s t : R) :
    (t-s) * ((x+j*h)^2 - (x+i*h)^2) - (j-i) * ((x+t*h)^2 - (x+s*h)^2)
      = (j-i)*(t-s)*(i+j-s-t)*h^2 := by
  grind only

/-- An integer index-sum gap cannot be cancelled by the bounded hidden-color error
    in the triple-weighted energy. -/
theorem midpointRigidity {W u v d e : Int} (hW : 0 < W) (hu : 0 < u) (hv : 0 < v)
    (err : (e.natAbs : Int) ≤ (u+v)*W) (balance : 3*u*v*d*W + e = 0) :
    d = 0 := by
  let m := u*v*W
  have hm : 0 < m := Int.mul_pos (Int.mul_pos hu hv) hW
  have uBound : u ≤ u*v := by
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (show 0 ≤ u by omega)
  have vBound : v ≤ u*v := by
    simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (show 0 ≤ v by omega)
  have cut : (u+v)*W ≤ 2*m := calc
    (u+v)*W ≤ (u*v+u*v)*W :=
      Int.mul_le_mul_of_nonneg_right (show u+v ≤ u*v+u*v by omega) (by omega)
    _ = 2*m := by dsimp [m]; grind only
  have eq : 3*(d*m) + e = 0 := calc
    3*(d*m) + e = 3*u*v*d*W + e := by dsimp [m]; grind only
    _ = 0 := balance
  have upper := Int.le_natAbs (a := e)
  have lower : -e ≤ (e.natAbs : Int) := by
    simpa only [Int.natAbs_neg] using Int.le_natAbs (a := -e)
  by_cases pos : 0 < d
  · have step : m ≤ d*m := by
      simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) (show 0 ≤ m by omega)
    omega
  · by_cases neg : d < 0
    · have step : d*m ≤ -m := by
        simpa using Int.mul_le_mul_of_nonneg_right (show d ≤ -1 by omega) (show 0 ≤ m by omega)
      omega
    · omega

/-- Each endpoint color lies in [0,M). Its contribution to the difference of
    two cross-multiplied secants is bounded by the sum of their lengths times M-1. -/
theorem hiddenColorSecantBound {M u v f₀ f₁ f₂ f₃ : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₀ : 0 ≤ f₀ ∧ f₀ < M) (h₁ : 0 ≤ f₁ ∧ f₁ < M)
    (h₂ : 0 ≤ f₂ ∧ f₂ < M) (h₃ : 0 ≤ f₃ ∧ f₃ < M) :
    ((v*(f₁-f₀) - u*(f₃-f₂)).natAbs : Int) ≤ (u+v)*(M-1) := by
  have bounds (w a b : Int) (hw : 0 ≤ w) (ha : 0 ≤ a ∧ a < M) (hb : 0 ≤ b ∧ b < M) :
      -(w*(M-1)) ≤ w*(b-a) ∧ w*(b-a) ≤ w*(M-1) := by
    constructor
    · simpa only [Int.mul_neg] using
        Int.mul_le_mul_of_nonneg_left (show -(M-1) ≤ b-a by omega) hw
    · exact Int.mul_le_mul_of_nonneg_left (by omega) hw
  have first := bounds v f₀ f₁ hv h₀ h₁
  have second := bounds u f₂ f₃ hu h₂ h₃
  rw [Int.add_mul]
  rcases Int.natAbs_eq (v*(f₁-f₀) - u*(f₃-f₂)) with h | h <;> omega

#print axioms squareSecantDifference
#print axioms midpointRigidity
#print axioms hiddenColorSecantBound

end PathWeaverFormal.WindowEnergySecant
