import PathWeaverFormal.Roth.Spectrum
import PathWeaverFormal.RothBudget

/-!
The outcome of the two spectral truncations. In particular, the rank
cost of the low phase uses the smaller loss for X, not the loss for Z.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical RothBudget
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b q h u d H g : Nat} {m M a : Real}

/-- This includes a reserve for both regularity and approximate annihilation. -/
def Reward (g : Nat) (m : Real) := dy g ≤ (99/100*m)^(64:Nat)

theorem Reward.low (le : 33/32≤m) : Reward 1 m := by
  unfold Reward
  rw [dy.one]
  have p := dy.bernoulli (by grind only : (0:Real)≤1/64) 64
  change 1+(64:Real)*(1/64)≤_ at p
  exact le_trans (by grind only : (2:Real) ≤ (1+1/64:Real)^(64:Nat))
    (R.pow_le (by grind only) (by grind only) _)

theorem Reward.big {k : Nat} (l : 2*(k+1)≤g) (le : dy g ≤ dy k*m) :
    Reward g m := by
  have c : dy (g-(k+1)) ≤ 99/100*m := by
    have e : dy g=dy k*(2*dy (g-(k+1))) := by
      calc
        _ = dy (k+(1+(g-(k+1)))) := by congr 1;omega
        _ = _ := by rw [dy.add,dy.add,dy.one]
    rw [e] at le
    have a := R.cancelL (dy.pos _) le
    have := dy.nn (g-(k+1))
    grind only
  apply le_trans _ (R.pow_le (dy.nn _) c 64)
  rw [← dy.mul]
  exact dy.mono (by omega)

private theorem cost_bound {i : Nat} (pq : 0<q) (le : u≤2^26*q^i) :
    cost q u+1 ≤ 2^67*q^(4+i) := by
  have f := Nat.pow_pos (n:=4) pq
  have pa : allowance q+1 ≤ 2^15*q^4 := by unfold allowance;omega
  have e : Empirical.observations u ≤ 2^50*q^i := by
    unfold Empirical.observations Empirical.allowance;omega
  have l := Nat.mul_le_mul pa e
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add,← Nat.pow_add] at l
  have := Nat.pow_pos (n:=4+i) pq
  unfold cost
  omega

private theorem payX (pq : 0<q) :
    (allowance q+1)*(2^42*q)^2 ≤ 2^160*rank b q .low := by
  have f := Nat.pow_pos (n:=4) pq
  have pa : allowance q+1 ≤ 2^15*q^4 := by unfold allowance;omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ pa)
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_mul_mul_comm,← Nat.pow_add,← Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))

private theorem payZ (pq : 0<q) {i : Nat} (le : u≤2^26*q^i) :
    (cost q u+1)*(2^42*2^h)^2 ≤ 2^151*q^(4+i)*2^(2*h) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (cost_bound pq le))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm h 2,
    Nat.mul_assoc,← Nat.mul_assoc (q^(4+i)),Nat.mul_comm (q^(4+i)) (2^(42*2)),
    ← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add]
  exact Nat.le_refl _

variable [NeZero n] {A B V W T X Y Z : Part n} {t : G n}
namespace Primitive
variable (r : Primitive n)

def Survey (A B W V T : Part n) (b q : Nat) :=
  ∃ (x : Phase) (S : Part n) (H d : Nat),
    ((S ⊆ V ∧ Loss W S H) ∨ (S ⊆ T ∧ Loss T S H)) ∧
    0<d ∧ (H+1)*d^2≤2^160*rank b q x ∧ Reward (gain b q x) (r.mass A B S d)

theorem survey (pq : 65536≤q) (hb : 8≤b) (eq : q=2^(8*b))
    (reg : Regime q b u h M a) (s : Smoothed A B W V T q u h M a X Y Z t) :
    r.Survey A B W V T b q := by
  obtain ⟨_,hm,_,pa⟩ := regime_size pq hb reg
  have pm : 0≤M := by grind only
  have p : 0<q := by omega
  have z : 1020/1024*(a*M) ≤ r.mass A B Z (↑(2^42*2^h : Nat)) := by
    rw [Semiring.natCast_mul,dy.cast,dy.cast]
    exact le_trans (r.concentrate s pm pa) (r.mask_pair _ _ _ _ _ _)
  have pd : 0<2^42*2^h := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have w : width q≤2^26*q^3 := by unfold width stride;omega
  rcases reg with ⟨rfl,rfl,_,ha⟩|⟨rfl,eh,mg,ha⟩|⟨rfl,rfl,mg,ha⟩
  · rcases r.split_mass s pm pa p with l|l
    · refine ⟨.largeSpectrum,Z,cost q (width q),2^42*2^1,.inr ⟨s.pz,s.lz⟩,pd,?_,?_⟩
      · have e := payZ (h:=1) p w
        rw [show 4+3=7 by decide] at e
        rw [rank]
        omega
      · rw [Semiring.natCast_mul,dy.cast,dy.cast]
        apply Reward.big (k:=0) (by rw [gain];omega)
        rw [dy.zero,Semiring.one_mul,gain]
        have qb : dy b≤q := by
          rw [eq,dy.cast]
          exact dy.mono (by omega)
        have e := R.mulL (show (1:Real)≤M by grind only) (R.nat0 q)
        grind only
    · refine ⟨.low,X,allowance q,2^42*q,.inl ⟨s.px,s.lx⟩,
        Nat.mul_pos (Nat.two_pow_pos _) p,payX p,?_⟩
      rw [Semiring.natCast_mul,dy.cast]
      have e := R.mulR ha pm
      apply Reward.low
      grind only
  · subst h
    refine ⟨.intermediate,Z,cost q (width q),2^42*2^b,.inr ⟨s.pz,s.lz⟩,pd,?_,?_⟩
    · apply Nat.le_trans (payZ (h:=b) p w)
      rw [rank,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by decide)))
    · apply Reward.big (k:=1) (by rw [gain];omega)
      rw [gain,dy.one]
      have := R.mulR ha pm
      grind only
  · refine ⟨.final,Z,cost q (2^15*q^4),2^42*2^1,.inr ⟨s.pz,s.lz⟩,pd,?_,?_⟩
    · have e := payZ (h:=1) (i:=4) (u:=2^15*q^4) p (by omega)
      rw [show 4+4=8 by decide] at e
      rw [rank]
      omega
    · have gb := Nat.le_mul_of_pos_right q (by omega : 0<b)
      apply Reward.big (k:=33) (by rw [gain];omega)
      rw [gain,show 33=1+32 by decide,dy.add,dy.one]
      have h := R.mulL z (dy.nn 32)
      have e : dy 32*a*M=M := by rw [ha,Semiring.one_mul]
      grind only

#print axioms survey
end Primitive
end
end PathWeaverFormal.Roth
