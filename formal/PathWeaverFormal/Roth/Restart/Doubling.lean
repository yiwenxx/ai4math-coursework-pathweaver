import PathWeaverFormal.Roth.Restart.Signals

/-! Weighted Young inequality transfers one mixed average to a doubled Fourier moment of one of the two outputs. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Split
variable {n h t i d : Nat} {x y z : Real}

theorem young (px : 0≤x) (py : 0≤y) (pz : 0≤z) (t : Nat) :
    2*((2*(t:Real)+2)*((x*x)^t*x*(y*z))) ≤
      2*(2*(t:Real)+1)*(x*x)^(t+1) +
        ((y*y)^(2*(t+1))+(z*z)^(2*(t+1))) := by
  have a := tangent (R.mul0 py pz) px (2*t+1)
  have b := R.sq (y^(2*(t+1))-z^(2*(t+1)))
  rw [show 2*t+1+1=2*(t+1) by omega,Semiring.pow_succ x (2*t),
    CommSemiring.mul_pow,Semiring.natCast_add,Semiring.natCast_mul,
    Semiring.natCast_one] at a
  simp only [CommSemiring.mul_pow,pow_mul,Semiring.pow_two] at a b ⊢
  grind only

variable {w : G n → Real} {X Y Z : Part n} {r : Primitive n}

theorem aggregate (r : Primitive n) (nn : ∀ k, 0≤w k) (X Y Z : Part n) (t : Nat) :
    2*((2*(t:Real)+2)*mixed r w X Y Z t) ≤
      2*(2*(t:Real)+1)*mass r w X (t+1) +
        (mass r w Y (2*(t+1))+mass r w Z (2*(t+1))) := by
  unfold mixed mass whole
  simp only [← sm.mul,← sm.add]
  apply sm.le
  intro k _
  have z := R.mulL (young (C.mag_nonneg (r.coeff X k)) (C.mag_nonneg (r.coeff Y k))
    (C.mag_nonneg (r.coeff Z k)) t) (nn k)
  simp only [amp,← C.sq_mag]
  grind only

def floorGoal (i : Nat) := 17/16+16*eps i

theorem floor_lo (i : Nat) : 17/16≤floorGoal i := by
  unfold floorGoal;have := ep i;grind only

theorem first_floor (j : Nat) : floorGoal 0≤target j := by
  apply le_trans _ (target_lo j)
  unfold floorGoal;have := small 0;grind only

theorem following (i : Nat) : floorGoal (i+1) ≤ (1-2*eps i)*floorGoal i := by
  have a := next_target i
  unfold outgoing target at a
  have := ep i
  have := R.mulR (small i) (le_of_lt (ep i))
  unfold floorGoal
  grind only

theorem cancel_power (eq : t+1=2^i) : (2*(t:Real)+2)*eps (2*i)=2*eps i := by
  have h := R.nat_le.mpr (Nat.le_of_eq eq)
  have l := R.nat_le.mpr (Nat.le_of_eq eq.symm)
  simp only [Semiring.natCast_add,Semiring.natCast_one,dy.cast] at h l
  have a := cancel (2*i)
  rw [show 10+2*i=10+i+i by omega,dy.add] at a
  suffices q : dy i*eps (2*i)=eps i by
    have b : (t:Real)+1=dy i := le_antisymm h l
    rw [← q,← b]
    grind only
  have b := cancel i
  rw [Semiring.mul_assoc] at a
  exact le_antisymm (R.cancelL (dy.pos _) (le_of_eq (a.trans b.symm)))
    (R.cancelL (dy.pos _) (le_of_eq (b.trans a.symm)))

theorem choose_side (nn : ∀ k, 0≤w k) (eq : t+1=2^i)
    (start : floorGoal i≤mass r w X (t+1))
    (high : (1-eps (2*i))*mass r w X (t+1) ≤ mixed r w X Y Z t) :
    floorGoal (i+1)≤mass r w Y (2*(t+1)) ∨
    floorGoal (i+1)≤mass r w Z (2*(t+1)) := by
  have s := aggregate r nn X Y Z t
  have := R.nat0 t
  have a := R.mulL high (by grind only : 0≤2*(t:Real)+2)
  have b := congrArg (· * mass r w X (t+1)) (cancel_power eq)
  have := small i
  have c := le_trans (following i) (R.mulL start (by grind only))
  grind only

end Split
end
end PathWeaverFormal.Roth.Restart
