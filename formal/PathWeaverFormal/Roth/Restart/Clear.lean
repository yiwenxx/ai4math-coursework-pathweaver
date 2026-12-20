import PathWeaverFormal.Roth.Restart.Tree
import PathWeaverFormal.Roth.Lift

/-! At moment order at least h+10, the spectrum with cutoff one half suffices. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Split
variable {n h j t : Nat} [NeZero n] {r : Primitive n} {A B D X : Part n} {S : Source n}

theorem total (r : Primitive n) (price : Price S B h) : whole (weight r S B)≤dy h := by
  have e := inversion r S B 0
  simp only [r.at_zero,Semiring.mul_one,whole,← sm.ofR] at e
  have l : F S B 0=whole (weight r S B) := congrArg C.re e
  rw [← l]
  exact F_le price _

omit [NeZero n] in
theorem decay {m : Real} (p : 0≤m) (u : 2*m≤1) (t : Nat) :
    dy t*(m*m)^t≤1 := by
  have a : 2*(m*m)≤1 := by
    have := R.mulR u p;grind only
  have z := R.pow_le (by have := R.sq m;grind only : 0≤2*(m*m)) a t
  rw [one_pow,CommSemiring.mul_pow] at z
  exact z

theorem truncate (dom : Dominated r A B S) (X : Part n) (t : Nat) :
    dy t*mass r (weight r S B) X t ≤
      dy t*r.mass A B X 2+whole (weight r S B) := by
  unfold mass Primitive.mass whole
  rw [← sm.mul,← sm.mul,← sm.add]
  apply sm.le
  intro k _
  have n0 := weight0 r S B k
  have m := C.mag_nonneg (r.coeff X k)
  unfold Primitive.mask amp
  rw [← C.sq_mag]
  split
  · have l := R.pow_le (R.sq _) (show (r.coeff X k).mag*(r.coeff X k).mag≤1 from
      by have e := r.coeff_le X k;have := R.mulL e m;grind only) t
    rw [one_pow] at l
    have a := R.mulL l n0
    have := R.mulL (dom k) (dy.nn t)
    have := R.mulL a (dy.nn t)
    grind only
  · rename_i e
    unfold Primitive.Spec at e
    have := R.mulL (decay m (by grind only) t) n0
    grind only

theorem peak (price : Price S B h) (dom : Dominated r A B S)
    (g : 17/16 ≤ mass r (weight r S B) X t)
    (high : h+10≤t) (quiet : r.Still X 2 D) :
    ∃ z, Reward 1 (B.size*smooth A D z) := by
  have b := dy.mono high
  rw [dy.add,show dy 10=1024 by unfold dy;grind only] at b
  have a := truncate dom X t
  have l := R.mulL g (dy.nn t)
  have s := total r price
  have m : 17/16-1/1024≤r.mass A B X 2 := by
    apply R.cancelL (dy.pos t)
    grind only
  have w := Primitive.retained A B quiet
  obtain ⟨z,v⟩ := peak_energy A B D
  have boost : 33/32≤Roth.energy A B D := by
    change 511/512*r.mass A B X 2≤_ at w
    grind only
  refine ⟨z,Reward.low ?_⟩
  apply R.cancelR (rel.pos A B)
  rw [Semiring.mul_assoc,CommRing.mul_comm (smooth A D z),← Semiring.mul_assoc,rel.cancel]
  apply le_trans (R.mulR boost (rel.nn _ _))
  exact v

theorem ready (j : Nat) : ht j+10 ≤ 2^steps j := by
  rw [steps,Nat.pow_add]
  have := Nat.two_pow_pos (64*j)
  unfold ht;omega

end Split
end
end PathWeaverFormal.Roth.Restart
