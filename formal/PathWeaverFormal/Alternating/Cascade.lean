import PathWeaverFormal.Alternating.Caps
import PathWeaverFormal.Alternating.Radix

/-! Shortening projected words by changing radix at each forward step. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Spread

namespace Cascade
variable {k t i j : Nat}

def widthBits (k i : Nat) := 2^(6*i)+12*k+4
def reach (k i : Nat) := side (widthBits k i)
def levels (k i : Nat) := 2^(6*i+8+ell k)
def rows (k t : Nat) := 2^(12*k-6*t)
def dim (k : Nat) := 2^(12*k)
def root (k : Nat) := 2^(2^(6*k))+1

theorem length_eq (ht : t≤k) : rows k t*2^(6*t)=dim k := by
  rw [rows,← Nat.pow_add,Nat.sub_add_cancel (by omega : 6*t≤12*k)];rfl

theorem next_fit (_hk : 0<k) (ht : ell k≤t) (i : Nat) :
    2*(dim k*reach k i)<(base (widthBits k (i-t)))^(2^(6*t)) := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left
    (show 2^(widthBits k (i-t))≤base (widthBits k (i-t)) by unfold base side;omega) _)
  unfold dim reach side widthBits
  rw [← Nat.pow_add,← Nat.pow_succ',← Nat.pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have a := ell_pos k
  have u := pow2 (show 6*i≤6*(i-t)+6*t by omega)
  rw [Nat.pow_add] at u
  have v := Nat.mul_le_mul_left (12*k+4) (pow2 (show 2≤6*t by omega))
  rw [Nat.add_assoc (2^(6*(i-t))),Nat.add_mul]
  omega

theorem valid (hk : 4≤k) (lo : ell k≤t) (hi : t≤k) (cap : i≤k) :
    Step (dim k) (reach k i) (trials k) (blocks t) (rows k t) (levels k i) (path k) := by
  have h := ell_le (k:=k) (by omega)
  refine ⟨Nat.two_pow_pos _,?_,?_,?_,Nat.two_pow_pos _,?_,?_⟩
  · unfold dim rows blocks
    rw [← Nat.pow_add,show 14+6*t+(12*k-6*t)=14+12*k by omega,Nat.pow_add]
  · exact pow2 (by omega : 17≤12*k-6*t)
  · unfold dim reach side widthBits rows levels
    rw [← Nat.pow_succ',← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have u := scaled k
    have v := Nat.mul_le_mul_right (2^ell k) (Nat.two_pow_pos (6*i))
    have z := Nat.le_mul_of_pos_right (2^(6*i)) (Nat.two_pow_pos (ell k))
    rw [Nat.add_right_comm (6*i) 8,Nat.pow_add _ _ 8,Nat.pow_add]
    omega
  · unfold trials blocks
    rw [← Nat.pow_succ']
    apply pow2
    have z := short_nat (by omega : 0<k) (show 60*k+2+1≤128*k by omega)
    exact Nat.le_trans z (Nat.le_trans (pow2 (by omega : 7+ell k≤14+6*t)) (by omega))
  · unfold levels path trials
    rw [← Nat.pow_add,← Nat.pow_succ']
    exact pow2 (by omega)

theorem spectrum (hk : 0<k) (hi : i≤k) :
    Cost (markCost (dim k) (widthBits k i)) (12*k+20+ell k) := by
  have b := narrow (short_nat hk (by omega : 6*i≤128*k))
  have c := tiny (short_nat hk (by omega : 12*k≤128*k))
  have l : Cost (widthBits k i+1+4) (14+ell k) := by
    have q := tiny (by decide : 9≤2^4)
    exact ((b.succ.mul c.succ).succ.mul q).up (by omega) |>.lower
      (by unfold widthBits;grind only)
  exact ((l.mul l).pow (Nat.le_refl (2^(12*k)))).up (by omega)

theorem primary (hk : 0<k) (ht : t≤k) (i : Nat) :
    Cost (forwardMain (blocks t) (2^(6*k-3*t)) (trials k) (levels k i))
      (6*k+6*i+3*t+120+2*ell k) := by
  have r := (tiny (by decide : 8≤2^3)).mul (buckets_cost (6*k-3*t))
  have body := r.pow (Nat.le_refl (2^(14+6*t)))
  exact (((heads hk t).mul body).pow (Nat.le_refl (2^(6*i+8+ell k)))).up (by omega)

end Cascade
end PathWeaverFormal.Alternating
