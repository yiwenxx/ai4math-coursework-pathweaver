import PathWeaverFormal.Alternating.Checks.Propagation

/-! Uniform budgets for a depth of six times the scale parameter. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches Cascade

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {i : Nat}

def fanIn (k : Nat) := 2^(16+2*ell k)
def width (k i : Nat) := (8*k+i)*2^i
def lengthAt (k i : Nat) := 2^(12*k-i)
def rangeAt (k i : Nat) := fanIn k^i*root k
def chunk (k i : Nat) := 2^(6*k-i+1)
def resolution (k i : Nat) := 2^(6*k-i+6+ell k)
def colors (k : Nat) := alphabet (12*k+80+3*ell k)
def allowance (k : Nat) := 2^(12*k)
def responses (k : Nat) := reply (colors k) (colors k) (fanIn k)
def indices (k i : Nat) := width k i*2^(i+1)

theorem width_step (k i : Nat) : width k (i+1)=width k i*2+2^(i+1) := by
  unfold width
  rw [← Nat.add_assoc,Nat.succ_mul,Nat.pow_succ,← Nat.mul_assoc]

theorem len_step (hi : i+1≤6*k) : lengthAt k i=lengthAt k (i+1)*2 := by
  unfold lengthAt
  rw [← Nat.pow_succ,show (12*k-(i+1)).succ=12*k-i by omega]

theorem width_bound (hi : i≤6*k) : width k i≤2^(i+4+ell k) := by
  rw [width,Nat.mul_comm,Nat.add_assoc,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (by omega : 8*k+i≤16*k)
    (times (by decide : 16≤2^4) k))

theorem width_short (hk : 4≤k) (hi : i≤6*k) : width k i≤2^(8*k) :=
  Nat.le_trans (width_bound hi) (pow2 (by have := ell_le (k:=k) (by omega);omega))

theorem table (hk : 4≤k) (hi : i+1≤6*k) :
    ∃ f : Fin (2^(i+1)) → Fin (fanIn k) → Fin (width k i*2), Isolates f := by
  have pk : 0<k := by omega
  have sm : width k i*2≤2^(8*k) := by
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (2^(i+1)))
      (Nat.le_of_eq (width_step k i).symm)) (width_short hk hi)
  apply family (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by decide))
    (Nat.two_pow_pos _) sm
  have q : 256*((8*k+2)*(8*k+i))≤2*fanIn k := by
    apply Nat.le_trans (Nat.mul_le_mul_left 256 (Nat.mul_le_mul
      (show 8*k+2≤16*k by omega) (show 8*k+i≤16*k by omega)))
    apply Nat.le_trans (mulPow (by decide : 256≤2^8)
      (mulPow (times (by decide : 16≤2^4) k) (times (by decide : 16≤2^4) k)))
    rw [fanIn,← Nat.pow_succ']
    exact pow2 (by omega)
  rw [Nat.pow_succ,Nat.mul_comm (2^i*2)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (2^i*2) q)

theorem copies_width (hk : 4≤k) (i : Nat) : 2^(i+1)≤width k i*2 := by
  rw [width,Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))

theorem index_bound (hk : 4≤k) (hi : i+1≤6*k) : indices k i ≤ 2^(14*k) :=
  Nat.le_trans (mulPow (width_short hk (by omega : i≤6*k)) (pow2 hi)) (pow2 (by omega))

theorem dim_eq (hi : i≤6*k) : lengthAt k i*2^i=dim k := by
  rw [lengthAt,← Nat.pow_add,Nat.sub_add_cancel (by omega),dim]

theorem fits (hk : 4≤k) (hi : i≤6*k) :
    2*rangeAt k i < (base (chunk k i))^(2^i) := by
  have z := ell_le (k:=k) (by omega)
  have a : 16+2*ell k≤2^(4+ell k) := by
    apply Nat.le_trans _ (times (by decide : 16≤2^4) k);omega
  have b : i≤2^(3+ell k) := Nat.le_trans (by omega : i≤8*k) (times (by decide : 8≤2^3) k)
  have c := Nat.le_trans (mulPow a b) (pow2 (by omega : 4+ell k+(3+ell k)≤6*k-1))
  have r : root k≤2^(2^(6*k)+1) := by
    rw [root,Nat.pow_succ]
    have := Nat.two_pow_pos (2^(6*k));omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (fanIn k^i) r))
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left (show 2^chunk k i≤base (chunk k i) by
    unfold base side;omega) _)
  rw [fanIn,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_succ',← Nat.pow_mul,
    chunk,← Nat.pow_add,show 6*k-i+1+i=6*k+1 by omega]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.pow_succ,show 6*k=(6*k-1)+1 by omega,Nat.pow_succ]
  have u := pow2 (by omega : 2≤6*k-1)
  omega

theorem enough_scales (hk : 4≤k) :
    dim k*(2*side (chunk k i))^2<2^resolution k i := by
  rw [dim,side,← Nat.pow_succ',← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have pk := scaled k
  unfold resolution chunk
  have h := Nat.le_mul_of_pos_right (2^(6*k-i)) (Nat.two_pow_pos (ell k))
  have g := Nat.le_mul_of_pos_left (2^ell k) (Nat.two_pow_pos (6*k-i))
  rw [Nat.add_right_comm (6*k-i) 6,Nat.pow_add _ _ 6,Nat.pow_add _ _ (ell k),Nat.pow_succ]
  omega

theorem guard (hk : 4≤k) (i : Nat) : markCost (dim k) (chunk k i)≤colors k := by
  have u := pow2 (show 6*k-i+1≤12*k by omega)
  have b : chunk k i + 1 + 4 ≤ 2^(12*k+3) := by
    unfold chunk
    rw [Nat.pow_add _ _ 3];have := Nat.two_pow_pos (12*k);omega
  have c := (narrow (short_nat (by omega : 0<k) (by omega : 12*k+3≤128*k))).lower b
  exact (((c.mul c).pow (Nat.le_refl (2^(12*k)))).up
    (by omega : _≤12*k+80+3*ell k)).le

theorem read_price (hk : 4≤k) (hi : i≤6*k) :
    primaryCost (precision k) (rarity k) (2^(6*k)) (width k i) (resolution k i) ≤ colors k := by
  have pk : 0<k := by omega
  have b := (tiny (by decide : 8≤2^3)).mul (bucket_bound pk (6*k))
  have c := (tiny (copies pk)).mul b
  exact ((c.pow (mulPow (Nat.le_refl (2^(6*k-i+6+ell k))) (width_bound hi))).up
    (by omega : _≤12*k+80+3*ell k)).le

theorem all_sensors (hk : 4≤k) (hi : i≤6*k) :
    Sensor (lengthAt k i) (rangeAt k i) (width k i) (colors k) (colors k)
      (2^precision k) (allowance k) := by
  have d : dim k≤(2^(6*k))^2 := by rw [dim,← Nat.pow_mul];exact pow2 (by omega)
  have u := sensor (m:=width k i) (fits hk hi)
    (by rw [dim_eq hi];exact Nat.two_pow_pos _)
    (show 0<rarity k by unfold rarity;omega) (Nat.two_pow_pos _)
    (by rw [dim_eq hi];exact d) (by rw [dim_eq hi];exact enough_scales (i:=i) hk) (room (by omega))
  rw [dim_eq hi] at u
  apply u.relax (Nat.le_refl _) (read_price hk hi) (guard hk i)
  apply Nat.le_trans (mulPow (Nat.le_refl _) (width_bound hi))
  exact pow2 (by have := ell_le (k:=k) (by omega);omega)

end
end Checks
end PathWeaverFormal.Alternating
