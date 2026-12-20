import PathWeaverFormal.Roth.Harmonics.Score

/-! The extra precision pays for truncation at a threshold tending to one. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Score
variable {n b j k l d e i D : Nat} {r : Primitive n} {A B W V U X : Part n}

theorem scale_order (l : Nat) : orderK (2*l)=orderK l*2^l := by
  rw [orderK,orderK,← Nat.pow_add];congr 1;omega

theorem enter {M : Real} (high : 9/8≤M) (room : b≤2^(l-2)) (l2 : 2≤l) :
    dy (Joint.floor (2*l)+Joint.floor l*b)≤M^orderK (2*l) := by
  have h := R.pow_le (dy.nn _) (Joint.begin_score high room l2) (2^l)
  rw [← dy.mul,← pow_mul,← scale_order,Nat.add_mul,Nat.mul_right_comm Joint.fine,
    show Joint.floor l*2^l=Joint.floor (2*l) by unfold Joint.floor;rw [← Nat.pow_add];congr 1;omega,
    show Joint.fine*2^l=Joint.floor l by rw [Joint.floor,Nat.pow_add];rfl] at h
  exact h

theorem retain (l : Nat) : 1≤dy (2^18)*(1-18*eps l)^orderK l := by
  have z : 1≤2*(1-18*eps l)^(2^(4+l)) := by
    have := ep l;have := small l
    have c := cancel l
    rw [show 10+l=6+(4+l) by omega,dy.add,show dy 6=64 by unfold dy;grind only] at c
    have t := bernoulli_neg (by grind only : 0≤18*eps l) (by grind only) (2^(4+l))
    rw [dy.cast,show dy (4+l)*(18*eps l)=18*(dy (4+l)*eps l) by grind only] at t
    grind only
  have q := R.pow_le (by grind only : (0:Real)≤1) z (2^18)
  rw [one_pow,CommSemiring.mul_pow,← pow_mul,← Nat.pow_add,
    show 4+l+18=22+l by omega] at q
  exact q

theorem overtake {M N : Real} (hj : 0<j) (p : 0≤M)
    (h : dy (i+Joint.floor l*j)≤M^orderK (2*l)) (next : (1-18*eps l)*M≤N) :
    dy (i+1+Joint.floor l*(j-1))≤N^orderK (2*l) := by
  have nn : 0≤1-18*eps l := by have := small l;grind only
  have t := R.pow_le (by grind only : (0:Real)≤1) (retain l) (2^l)
  rw [one_pow,CommSemiring.mul_pow,← dy.mul,← pow_mul,← scale_order,← Nat.pow_add] at t
  apply le_trans _ (R.pow_le (R.mul0 nn p) next _)
  rw [CommSemiring.mul_pow]
  apply R.cancelL (dy.pos (2^(18+l)))
  rw [← dy.add,← Semiring.mul_assoc]
  apply le_trans _ (R.mulR t (R.pow0 p _))
  rw [Semiring.one_mul]
  apply le_trans _ h
  apply dy.mono
  have e : Joint.floor l*j=Joint.floor l*(j-1)+Joint.floor l := by
    rw [← Nat.mul_succ,show (j-1).succ=j by omega]
  have f : Joint.floor l=2*2^(18+l) := by
    rw [Joint.floor,show 19+l=18+l+1 by omega,Nat.pow_succ']
  have := Nat.two_pow_pos (18+l)
  omega

theorem small_top (s : score r A B W V b 0 D<Joint.floor 0)
    (u : b<2^l) : score r A B W V b l D≤2^(19+2*(2*l)) := by
  let F := score r A B W V b
  by_cases z : 0<F l D
  · obtain ⟨j,S,X,hj,p,dom,sx,lx,v⟩ := realize z
    have compare (t : Nat) (ht : t=0) :
        F l D+Joint.floor l*j≤(F 0 D+Joint.floor 0*j+1)*2^(2*l) := by
      have c := cap hj p dom sx lx t
      have q := Refine.shrink (cross_nonneg _ _ _ _) v c (show 2*t=0 by omega)
      change F l D+Joint.floor l*j≤(F t D+Joint.floor t*j+1)*2^(2*l) at q
      rwa [ht] at q
    have a := compare 0 rfl
    have g : F 0 D+Joint.floor 0*j+1≤Joint.floor 0*2^(2*l) := by
      have q := Nat.le_trans (by omega : j+1≤2^l)
        (Nat.pow_le_pow_right (by decide) (by omega : l≤2*l))
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ q)
      rw [Nat.mul_succ]
      change F 0 D<Joint.floor 0 at s
      omega
    have q := Nat.mul_le_mul_right (2^(2*l)) g
    rw [Joint.floor,Nat.add_zero,← Nat.pow_add,← Nat.pow_add,
      show 19+2*l+2*l=19+2*(2*l) by omega] at q
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) a) q
  · exact Nat.le_trans (Nat.le_of_not_gt z) (Nat.zero_le _)

end Score
end
end PathWeaverFormal.Roth.Restart.Harmonics
