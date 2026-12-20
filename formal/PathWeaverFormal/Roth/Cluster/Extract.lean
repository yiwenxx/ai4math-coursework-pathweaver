import PathWeaverFormal.Roth.Cluster.Tensor

/-! Picking a single term of a translated moment, without any factorial estimates. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n : Nat} {a : Real} {X : Part n} {D : G n → G n → Real}

def nonnegPowers (X : Part n) (D : G n → G n → Real) :=
  ∀ v : Nat, 0≤mean X X (fun x y => D x y^v)

def shiftedPower (X : Part n) (D : G n → G n → Real) (a : Real) (i j : Nat) :=
  mean X X (fun x y => D x y^i*(a+D x y)^j)

private theorem move (X : Part n) (D : G n → G n → Real) (a : Real) (i j : Nat) :
    shiftedPower X D a i (j+1) = a*shiftedPower X D a i j + shiftedPower X D a (i+1) j := by
  unfold shiftedPower
  rw [←mean_mul,←mean_add]
  apply congrArg (mean X X)
  funext x y
  rw [Semiring.pow_succ,Semiring.pow_succ]
  grind only

private theorem nn (p : nonnegPowers X D) (pa : 0≤a) (i j : Nat) :
    0≤shiftedPower X D a i j := by
  induction j generalizing i with
  | zero => simpa only [shiftedPower,Semiring.pow_zero,Semiring.mul_one] using p i
  | succ j ih =>
    rw [move]
    have := R.mul0 pa (ih i)
    have := ih (i+1);grind only

private theorem first (p : nonnegPowers X D) (pa : 0≤a) (i j r : Nat) :
    a^r*shiftedPower X D a i j ≤ shiftedPower X D a i (j+r) := by
  induction r with
  | zero => rw [Nat.add_zero,Semiring.pow_zero,Semiring.one_mul];exact le_refl _
  | succ r ih =>
    rw [← Nat.add_assoc,move,Semiring.pow_succ]
    have := R.mulL ih pa
    have := nn p pa (i+1) (j+r)
    grind only

private theorem linear (p : nonnegPowers X D) (pa : 0≤a) (i j r : Nat) :
    (r:Real)*a^r*shiftedPower X D a (i+1) j ≤ a*shiftedPower X D a i (j+r) := by
  induction r with
  | zero =>
    rw [Semiring.natCast_zero,Semiring.zero_mul,Semiring.zero_mul]
    exact R.mul0 pa (nn p pa _ _)
  | succ r ih =>
    rw [← Nat.add_assoc,move,Semiring.pow_succ,Semiring.natCast_succ]
    have := R.mulL ih pa
    have := R.mulL (first p pa (i+1) j r) pa
    grind only

theorem extract (p : nonnegPowers X D) (pa : 0≤a) (r t : Nat) :
    ((r:Real)*a^r)^t*mean X X (fun x y => D x y^t) ≤
      a^t*mean X X (fun x y => (a+D x y)^(t*r)) := by
  have main (j i v : Nat) : ((r:Real)*a^r)^v*shiftedPower X D a (i+v) j ≤
      a^v*shiftedPower X D a i (j+v*r) := by
    induction v generalizing i j with
    | zero => simp only [Nat.zero_mul,Nat.add_zero];exact le_refl _
    | succ v ih =>
      rw [show i+v.succ=i+1+v by omega,Nat.succ_mul,← Nat.add_assoc,
        Semiring.pow_succ,Semiring.pow_succ]
      have := R.mulR (ih j (i+1)) (R.mul0 (R.nat0 r) (R.pow0 pa r))
      have := R.mulL (linear p pa i (j+v*r) r) (R.pow0 pa v)
      grind only
  simpa only [shiftedPower,Nat.zero_add,Semiring.pow_zero,Semiring.mul_one,Semiring.one_mul]
    using main 0 0 t


theorem extract_odd (p : nonnegPowers X D) (pa : 0≤a) (r t : Nat) :
    a*(((r:Real)*a^r)^t*mean X X (fun x y => D x y^t)) ≤
      a^t*mean X X (fun x y => (a+D x y)^(t*r+1)) := by
  have u : a*mean X X (fun x y => (a+D x y)^(t*r)) ≤
      mean X X (fun x y => (a+D x y)^(t*r+1)) := by
    simpa only [shiftedPower,Semiring.pow_zero,Semiring.pow_one,Semiring.one_mul]
      using first p pa 0 (t*r) 1
  apply le_trans (R.mulL (extract p pa r t) pa)
  rw [CommSemiring.mul_left_comm]
  exact R.mulL u (R.pow0 pa _)

theorem odd_le {x y : Real} (b : x≤y) (py : 0≤y) (v : Nat) :
    x^(2*v+1)≤y^(2*v+1) := by
  by_cases h : 0≤x
  · exact R.pow_le h b _
  · rw [Semiring.pow_succ]
    have t := R.mulL (show x≤0 by grind only) (High.even (v:=v) x)
    have := R.pow0 py (2*v+1)
    simpa only [Semiring.mul_zero] using le_trans t (by rw [Semiring.mul_zero];assumption :
      x^(2*v)*0≤y^(2*v+1))

end
end PathWeaverFormal.Roth.Restart.Cluster
