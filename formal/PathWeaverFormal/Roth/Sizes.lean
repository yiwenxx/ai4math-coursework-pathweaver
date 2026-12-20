import PathWeaverFormal.Roth.Regular
import PathWeaverFormal.Roth.Survey

/-! Bounds uniform in all four phases. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical RothBudget Primitive
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {b q d H n e : Nat} {x : Phase}

structure Scale (b q : Nat) : Prop where
  hb : 8≤b
  eq : q=2^(8*b)

def overhead : Nat := 2^170

namespace Scale
variable (p : Scale b q)
include p

theorem big : 2^64≤q := by
  have := p.hb
  rw [p.eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem pq : 65536≤q := by have := p.big;omega
theorem pos : 0<q := by have := p.pq;omega
theorem sb : 11≤step b := by have := p.hb;unfold step;omega

theorem small_rank (x : Phase) : rank b q x≤q^8 := by
  have d : 2^(2*b)≤q := by rw [p.eq];exact Nat.pow_le_pow_right (by decide) (by omega)
  cases x with
  | low => exact Nat.pow_le_pow_right p.pos (by decide : 6≤8)
  | largeSpectrum => exact Nat.pow_le_pow_right p.pos (by decide : 7≤8)
  | intermediate =>
    rw [rank,Nat.pow_succ q 7]
    exact Nat.mul_le_mul_left _ d
  | final => exact Nat.le_refl _

theorem spare : q^20≤2^(256*b) := by
  rw [p.eq,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room (h : d≤2*q^20) : 65536*(6*d+1)≤2^(256*b) := by
  have u : 2^64*q^20≤2^(256*b) := by
    have := p.hb
    rw [p.eq,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.pow_pos (n:=20) p.pos
  omega

omit p in
theorem limit_le (h : (H+1)*d^2≤2^160*rank b q x) :
    limit H d≤overhead*rank b q x := by
  calc
    _ = 8*(d^2*(H+3)) := Nat.mul_assoc _ _ _
    _ ≤ 8*(d^2*(3*(H+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 24*((H+1)*d^2) := by grind only
    _ ≤ _ := by unfold overhead;omega

theorem cheap (h : (H+1)*d^2≤2^160*rank b q x) :
    limit H d≤2^(256*b) := by
  apply Nat.le_trans (limit_le h)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (p.small_rank x))
  have := p.hb
  rw [overhead,p.eq,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem capacity {L : List Phase} (pay : (L.map (gain b q)).sum≤overhead*q^2)
    (le : d≤1+overhead*(L.map (rank b q)).sum) : d≤q^20 := by
  have hb := p.hb
  have h := (RothBudget.costs (by omega) p.eq L).1
  have s := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<b by omega))
    (Nat.le_trans h (Nat.mul_le_mul_left _ pay))
  rw [Nat.mul_left_comm,← Nat.pow_add] at s
  have top : (1+overhead*overhead)≤q^11 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left p.big 11)
    unfold overhead
    decide
  have k := Nat.pow_pos (n:=7+2) p.pos
  rw [show q^20=q^11*q^(7+2) by rw [← Nat.pow_add]]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ top)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.le_trans le (Nat.add_le_add k (Nat.mul_le_mul_left _ s))

variable [NeZero n]
theorem regular (r : Primitive n) {Γ : List (G n)} (h : Γ.length≤q^20) (e : Nat) :
    Nonempty (r.Reg Γ b e) := r.tune Γ b e (p.room (by omega))

end Scale
end
end PathWeaverFormal.Roth
