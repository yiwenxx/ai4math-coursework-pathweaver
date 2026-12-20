import PathWeaverFormal.Alternating.Balanced.Sparse
import PathWeaverFormal.Alternating.Checks.Main

/-! The number of sums added at transition i is floor(2^(i+1)/k)+1.
The primary and guard alphabets have separate budgets. -/
namespace PathWeaverFormal.Alternating.Balanced
open Classical FiniteTables Shell DigitPalette Routes Spread Batches Cascade Checks
noncomputable section
variable {k i : Nat}

def fanBits (k : Nat) := 22+ell k+ell (ell k)
def arityAt (k : Nat) := 2^fanBits k
def extra (k i : Nat) := 2^(i+1)/k+1
def blocksAt (k : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => blocksAt k i*2+extra k i

def depth (k : Nat) := 6*k+ell k
def digits (k : Nat) := 6*k+3*ell k+2*ell (ell k)
def radixAt (k : Nat) := 2^(2^digits k)+1
def boundAt (k i : Nat) := arityAt k^i*radixAt k
def bitsAt (k i : Nat) := 2^(digits k-i+1)
def levelsAt (k i : Nat) := 2^(digits k-i+6)
def outerLog (k : Nat) := 12*k+90+4*ell k+2*ell (ell k)
def innerLog (k : Nat) := 12*k+20+ell k
def outerSize (k : Nat) := alphabet (outerLog k)
def guardSize (k : Nat) := alphabet (innerLog k)
def replySize (k : Nat) := reply (guardSize k) (guardSize k) (arityAt k)
def slack (k : Nat) := 2^(24*k)

theorem depth_le (hk : 4≤k) : depth k≤7*k := by
  have := ell_le (k:=k) (by omega)
  unfold depth;omega

theorem digits_le (hk : 4≤k) : digits k≤11*k := by
  have := ell_le (k:=k) (by omega)
  have h := ell_le (ell_pos k)
  unfold digits;omega

theorem width_charge (k i : Nat) :
    k*(blocksAt k i+1)≤(2*k+i)*2^i := by
  induction i with
  | zero => simp [blocksAt,Nat.mul_comm]
  | succ i ih =>
    have b := Nat.mul_div_le (2^(i+1)) k
    rw [Nat.pow_succ] at b
    rw [Nat.mul_add,Nat.mul_one] at ih
    rw [blocksAt,extra,Nat.mul_add,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,
        ← Nat.add_assoc (2*k),Nat.add_mul,Nat.pow_succ,← Nat.mul_assoc (2*k+i)]
    omega

theorem width (hk : 4≤k) (hi : i≤depth k) : blocksAt k i ≤ 2^(i+4) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<k by omega)
  apply Nat.le_trans (Nat.mul_le_mul_left k (Nat.le_succ _))
  apply Nat.le_trans (width_charge k i)
  have := depth_le hk
  rw [Nat.pow_add,Nat.mul_left_comm k,Nat.mul_comm (2^i)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem positive (k i : Nat) : 0<blocksAt k i := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i => exact Nat.succ_pos (blocksAt k i*2+2^(i+1)/k)

theorem extra_le (hk : 4≤k) (i : Nat) : extra k i ≤ blocksAt k i*2 := by
  have low : 2^i ≤ blocksAt k i := by
    induction i with
    | zero => simp [blocksAt]
    | succ i ih =>
      rw [blocksAt,Nat.pow_succ]
      omega
  have t := Nat.mul_le_mul_right (2^(i+1)/k) (show 2≤k by omega)
  have u := Nat.mul_div_le (2^(i+1)) k
  have v := Nat.two_pow_pos (i+1)
  apply Nat.le_trans _ (Nat.mul_le_mul_right 2 low)
  rw [← Nat.pow_succ]
  unfold extra
  omega

theorem sums (hk : 4≤k) (hi : i+1≤depth k) :
    ∃ f : Fin (extra k i) → Fin (arityAt k) → Fin (blocksAt k i*2), Isolates f := by
  have fan : 4*arityAt k≤2^(fanBits k+2) := by
    rw [arityAt,Nat.pow_add,Nat.mul_comm];exact Nat.le_refl _
  apply sparse_family (Nat.mul_pos (positive ..) (by decide)) (Nat.two_pow_pos _) fan
  have p : blocksAt k i*2 ≤ 16*k*extra k i := by
    apply Nat.le_trans (Nat.mul_le_mul_right 2 (width hk (by omega : i≤depth k)))
    have a := Nat.lt_div_mul_add (a:=2^(i+1)) (by omega : 0<k)
    have b : 2^(i+1) ≤ k*extra k i := by
      rw [extra,Nat.mul_add,Nat.mul_one,Nat.mul_comm k];omega
    rw [Nat.pow_add,Nat.mul_assoc 16 k]
    apply Nat.le_trans _ (Nat.mul_le_mul_left 16 b)
    rw [Nat.pow_succ];omega
  have q : 256*((fanBits k+2+4)*(16*k)) ≤ 2*arityAt k := by
    have small : fanBits k+2+4 ≤ 32*ell k := by
      unfold fanBits;have := ell_pos k;have := ell_le (ell_pos k);omega
    apply Nat.le_trans (mulPow (by decide : 256≤2^8)
      (mulPow (Nat.le_trans small (times (by decide : 32≤2^5) (ell k)))
        (times (by decide : 16≤2^4) k)))
    rw [arityAt,← Nat.pow_succ']
    exact pow2 (by unfold fanBits;omega)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p))
  rw [← Nat.mul_assoc (fanBits k+2+4),← Nat.mul_assoc 256,Nat.mul_comm (extra k i)]
  exact Nat.mul_le_mul_right _ q

theorem fits_base (hk : 4≤k) (hi : i≤depth k) :
    2*boundAt k i < (base (bitsAt k i))^(2^i) := by
  have h := depth_le hk
  have u := ell_le (k:=k) (by omega)
  have v := ell_le (ell_pos k)
  have a : fanBits k ≤ 2^(4+ell k) :=
    Nat.le_trans (by unfold fanBits;omega : fanBits k ≤16*k) (times (by decide : 16≤2^4) k)
  have b := Nat.le_trans (by omega : i≤8*k) (times (by decide : 8≤2^3) k)
  have f : fanBits k*i ≤ 2^(digits k-1) :=
    Nat.le_trans (mulPow a b) (pow2 (by unfold digits;omega))
  have r : radixAt k ≤ 2^(2^digits k+1) := by
    rw [radixAt,Nat.pow_succ]
    have := Nat.two_pow_pos (2^digits k);omega
  unfold boundAt
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (arityAt k^i) r))
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left (show 2^bitsAt k i≤base (bitsAt k i) by
    unfold base side;omega) _)
  have eq : digits k-i+1+i=digits k+1 := by unfold digits depth at *;omega
  rw [arityAt,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_succ',← Nat.pow_mul,
    bitsAt,← Nat.pow_add,eq]
  apply Nat.pow_lt_pow_right (by decide)
  have big := pow2 (by unfold digits;omega : 2≤digits k-1)
  have step : 2^digits k=2^(digits k-1)*2 := by
    rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by unfold digits;omega : 1≤digits k)]
  rw [Nat.pow_succ];omega

theorem resolution_ok (hk : 4≤k) (hi : i≤depth k) :
    dim k*(2*side (bitsAt k i))^2 < 2^levelsAt k i := by
  have low := Nat.le_trans (scaled k) (pow2 (by unfold depth at hi;unfold digits;omega :
    ell k≤digits k-i))
  rw [dim,side,← Nat.pow_succ',← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [bitsAt,levelsAt,Nat.pow_add _ _ 6,Nat.pow_succ]
  omega

theorem sensors (hk : 4≤k) (hi : i≤depth k) :
    Sensor (lengthAt k i) (boundAt k i) (blocksAt k i) (outerSize k) (guardSize k)
      (2^precision k) (slack k) := by
  have pk : 0<k := by omega
  have step := depth_le hk
  have ds := digits_le hk
  have dim0 : lengthAt k i*2^i = dim k := by
    rw [lengthAt,← Nat.pow_add,Nat.sub_add_cancel (by omega),dim]
  have cap : dim k≤(2^(6*k))^2 := by rw [dim,← Nat.pow_mul];exact pow2 (by omega)
  have both := sensor (m:=blocksAt k i) (fits_base hk hi)
    (by rw [dim0];exact Nat.two_pow_pos _)
    (show 0<rarity k by unfold rarity;omega) (Nat.two_pow_pos _)
    (by rw [dim0];exact cap) (by rw [dim0];exact resolution_ok hk hi) (room pk)
  rw [dim0] at both
  apply both.relax (Nat.le_refl _)
  · have b := (tiny (by decide : 8≤2^3)).mul (bucket_bound pk (6*k))
    have c := (tiny (copies pk)).mul b
    exact ((c.pow (mulPow (Nat.le_refl (2^(digits k-i+6))) (width hk hi))).up
      (by unfold outerLog digits;unfold depth at hi;omega : _≤outerLog k)).le
  · have u := pow2 (show digits k-i+1≤12*k by omega)
    have b : bitsAt k i + 1 + 4 ≤ 2^(12*k+3) := by
      unfold bitsAt
      rw [Nat.pow_add _ _ 3];have := Nat.two_pow_pos (12*k);omega
    have c := (narrow (short_nat pk (by omega : 12*k+3≤128*k))).lower b
    exact (((c.mul c).pow (Nat.le_refl (2^(12*k)))).up
      (by unfold innerLog;omega : _≤innerLog k)).le
  · apply Nat.le_trans (mulPow (Nat.le_refl (2^(digits k-i+6))) (width hk hi))
    exact pow2 (by omega)

end
end PathWeaverFormal.Alternating.Balanced
