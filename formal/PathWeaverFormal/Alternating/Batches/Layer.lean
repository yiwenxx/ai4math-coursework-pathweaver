import PathWeaverFormal.Alternating.Batches.Sizes

/-! One polynomial projection, followed by a change of radix. The extra
slack in the bit length absorbs the integer coefficients. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Cascade

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {i j a l T : Nat}

def bits (T i : Nat) := 2^(6*i)+2^(12*T)
def radius (T i : Nat) := 2^bits T i
def scalesAt (T i : Nat) := 2^(6*i+20*T)
def labelBits (k T i : Nat) := 6*k+6*i+200*T
def guardBits (k T : Nat) := 12*k+20*T
def faults (T i : Nat) := 2^(6*i+28*T)

namespace Plan
variable (p : Plan k t T)
include p

theorem grow_bound : (arity t T+1)^parts T ≤ 2^(2^(12*T)) := by
  apply Nat.le_trans (Nat.pow_le_pow_left upper _)
  rw [←Nat.pow_mul,show 12*T=6*T+6*T by omega,Nat.pow_add]
  have b := Nat.mul_le_mul_left 8 (Nat.le_of_lt (Nat.lt_two_pow_self (n:=T)))
  have v := pow2 (show 3+T≤6*T by have := p.pt;omega)
  rw [Nat.pow_add] at v
  exact pow2 (Nat.mul_le_mul_right _ (by have := p.pt;omega))

theorem fit_next (i : Nat) :
    2*((arity t T+1)^parts T * radius T (i+T)) < (base (bits T i))^parts T := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p.grow_bound))
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left
    (show 2^(bits T i)≤base (bits T i) by unfold base side;omega) _)
  rw [radius,←Nat.pow_add,←Nat.pow_succ',←Nat.pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  unfold bits parts
  rw [Nat.mul_add,Nat.pow_add _ (6*i),Nat.add_mul]
  have e := Nat.mul_le_mul_left (2^(12*T)) (pow2 (show 2≤6*T by have := p.pt;omega))
  have := Nat.two_pow_pos (12*T)
  omega

theorem scales_bound (i : Nat) : Cascade.rows k T *
    (2*((arity t T+1)^parts T*radius T i))^2 < 2^scalesAt T i := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p.grow_bound)) _))
  rw [radius,Cascade.rows,←Nat.pow_add,←Nat.pow_succ',←Nat.pow_mul,←Nat.pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have pt := p.pt
  have a : k≤2^(12*T) := Nat.le_trans (scaled k) (pow2 (by have := p.low;omega))
  have u : 2^(6*i)≤2^(6*i+12*T) := pow2 (by omega)
  have v : 2^(12*T)≤2^(6*i+12*T) := pow2 (by omega)
  have c := pow2 (show 6*i+12*T+6≤6*i+20*T by omega)
  rw [Nat.pow_add] at c
  unfold scalesAt bits
  have := p.pk
  omega

theorem guard_cost (hi : i≤2*k) : Cost (markCost (dim k) (bits T i)) (guardBits k T) := by
  have u := pow2 (show 6*i≤12*k by omega)
  have v := pow2 (show 12*T≤12*k by have := p.cap;omega)
  have b : bits T i + 1 + 4 ≤ 2^(12*k+3) := by
    unfold bits
    rw [Nat.pow_add]
    have := Nat.two_pow_pos (12*k)
    omega
  have c := (narrow (short_nat p.pk (by have := p.pk;omega : 12*k+3≤128*k))).lower b
  exact ((c.mul c).pow (Nat.le_refl (2^(12*k)))).up
    (by unfold guardBits;have := p.low;have := p.pt;omega)

theorem shell_cost (i : Nat) :
    Cost (primaryCost (precision k) (rarity k) (2^(6*k-3*T)) (arity t T) (scalesAt T i))
      (labelBits k T i) := by
  have b := (tiny (by decide : 8≤2^3)).mul (bucket_bound p.pk (6*k-3*T))
  have c := (tiny (copies p.pk)).mul b
  have u := Nat.le_trans (Nat.le_succ _) (upper (t:=t) (T:=T))
  exact (c.pow (mulPow (Nat.le_refl (2^(6*i+20*T))) u)).up
    (by unfold labelBits;have := p.low;have := p.pt;omega)

theorem layer (hi : i≤2*k) :
    Tracked (dim k) (radius T (i+T)) (dim k) (radius T i)
      (alphabet (labelBits k T (i+T))) (alphabet (guardBits k T)) (arity t T) (fan t)
      (2^precision k) (faults T (i+T)) := by
  have e := length_eq (k:=k) p.cap
  have a : Cascade.rows k T≤(2^(6*k-3*T))^2 := by
    rw [← Nat.pow_mul];exact pow2 (by have := p.cap;omega)
  have q := project (Nat.two_pow_pos (12*k-6*T)) (show 0<rarity k by
    unfold rarity;have := p.pk;omega) (Nat.two_pow_pos _) a
    (p.scales_bound (i+T)) p.turns p.expansion (room p.pk)
  have y := change _ _ (Cascade.rows k T) _ (2^precision k) (p.fit_next i)
  have z := q.compose y
  change Tracked (Cascade.rows k T*2^(6*T)) _ (Cascade.rows k T*2^(6*T)) _ _ _ _ _ _ _ at z
  unfold parts at z
  rw [e,Nat.one_pow,Nat.mul_one,Nat.one_mul,Nat.mul_one,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at z
  apply z.relax (p.shell_cost _).le (p.guard_cost hi).le _ (Nat.le_refl _)
  apply Nat.le_trans (mulPow (Nat.le_refl _) (Nat.le_trans (Nat.le_succ _) upper))
  exact pow2 (by have := p.pt;omega)

end Plan
end
end Batches
end PathWeaverFormal.Alternating
