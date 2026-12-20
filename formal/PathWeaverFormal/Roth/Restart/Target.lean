import PathWeaverFormal.Roth.Restart.FineSlice

/-! The cumulative energy loss is a geometric series, including the integer rounding of all records. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {b j v m n : Nat} {x y M a : Real}

def target (j : Nat) := 9/8-32*eps j
def outgoing (j : Nat) := target j-32*eps j

theorem target_lo (j : Nat) : 35/32≤target j := by
  unfold target;have := small j;grind only
theorem target_hi (j : Nat) : target j≤9/8 := by
  unfold target;have := ep j;grind only
theorem outgoing_lo (j : Nat) : 17/16≤outgoing j := by
  unfold outgoing;have := target_lo j;have := small j;grind only
theorem next_target (j : Nat) : outgoing (j+1)=target j := by
  have t := cancel (j+1)
  rw [← Nat.add_assoc,dy.add,dy.one,Semiring.mul_assoc] at t
  have e : 2*eps (j+1)=eps j :=
    le_antisymm (R.cancelL (dy.pos _) (le_of_eq (t.trans (cancel j).symm)))
      (R.cancelL (dy.pos _) (le_of_eq ((cancel j).trans t.symm)))
  unfold outgoing target;grind only

theorem absorb (h : 2^(10+j)*m≤v) : dy m≤(1+eps j)^v := by
  have t := dy.bernoulli (le_of_lt (ep j)) (2^(10+j))
  rw [dy.cast,cancel] at t
  have g := R.pow_le (by grind only : (0:Real)≤2) (by grind only :
    2≤(1+eps j)^(2^(10+j):Nat)) m
  rw [← pow_mul] at g
  have := ep j
  exact le_trans g (R.pow_mono (by grind only) h)

theorem recover (py : 0≤y) (pv : 0<v) (pay : 2^(10+j)*m≤v)
    (h : x^v≤dy m*y^v) : (1-eps j)*x≤y := by
  have t : x≤(1+eps j)*y := by
    have := ep j
    apply R.of_pow (R.mul0 (by grind only) py) pv
    rw [CommSemiring.mul_pow]
    exact le_trans h (R.mulR (absorb pay) (R.pow0 py _))
  have := small j
  have h1 := R.mulL t (by grind only : 0≤1-eps j)
  have h2 := R.mul0 (R.sq (eps j)) py
  grind only

private theorem combine (pm : 0≤M) (u : 1-eps j≤a) (l : (1-eps j)*target j≤M) :
    outgoing j≤(1-6*eps j)*(a*M) := by
  have := small j;have := ep j;have := target_lo j;have := target_hi j
  have y : 0≤target j := by grind only
  have w : (1-2*eps j)*target j≤a*M := by
    have e := R.mono u l (by grind only) pm
    have := R.mul0 (R.sq (eps j)) y
    grind only
  have e := R.mulL w (by grind only : 0≤1-6*eps j)
  have t := R.mul0 (R.sq (eps j)) y
  have s := R.mulL (target_hi j) (le_of_lt (ep j))
  unfold outgoing;grind only

theorem high_survives (pm : 0≤M) (pa : 0≤a) (pk : 0<v)
    (h : dy ((cut j+2)*v)≤M^v) (e : dy (cut j)*a=1) :
    outgoing j≤(1-6*eps j)*(a*M) := by
  rw [dy.mul] at h
  have l := R.mulL (R.of_pow pm pk h) pa
  rw [dy.add,← Semiring.mul_assoc,CommRing.mul_comm a (dy _),e,
    show dy 2=4 by unfold dy;grind only] at l
  have := small j;have := ep j;have := target_hi j
  have z := R.mulL l (by grind only : 0≤1-6*eps j)
  unfold outgoing;grind only

namespace Index
variable (p : Index b j)
include p

theorem rounding : 2^(10+j)*(8*span b j+1)≤precision b j := by
  have := span_pos b j
  apply Nat.le_trans (Nat.mul_le_mul_left _ (show 8*span b j+1≤2^4*span b j by omega))
  rw [p.precision_eq]
  simp only [span,← Nat.pow_add]
  have := p.len
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem screening : 2^(10+j)*cut j≤order b j := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ p.cut_span)
  simp only [span,order,← Nat.pow_add]
  have := p.len
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem low_survives (pm : 0≤M) (pa : 0≤a)
    (e : dy (cut j)*a^order b j=1)
    (l : target j^precision b j≤dy (8*span b j+1)*M^precision b j) :
    outgoing j≤(1-6*eps j)*(a*M) := by
  have s := recover (x:=1) pa (order_pos b j) p.screening
    (by rw [one_pow,e];exact le_refl _)
  rw [Semiring.mul_one] at s
  exact combine pm s (recover pm (precision_pos _ _) p.rounding l)
end Index

theorem start_record (b j : Nat) : dy (8*order b j)≤target j^precision b j := by
  rw [precision,pow_mul,dy.mul]
  have h : dy 8≤(35/32:Real)^(64:Nat) := by unfold dy;grind only
  exact R.pow_le (dy.nn _)
    (le_trans h (R.pow_le (by grind only) (target_lo j) _)) _
end
end PathWeaverFormal.Roth.Restart
