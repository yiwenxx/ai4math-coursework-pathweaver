import PathWeaverFormal.Alternating.Costs

/-! All recursive projections fit in one range of squared-step scales. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette

variable {k b c t : Nat}

theorem ell_pos (k : Nat) : 0<ell k := Nat.succ_pos _
theorem ell_le (hk : 0<k) : ell k≤k := by
  have a := Nat.log2_self_le (Nat.ne_of_gt hk)
  exact Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_lt (Nat.lt_two_pow_self (n:=k)) (Nat.le_trans (pow2 (show k≤k.log2 from h)) a)

theorem limit_cost (hk : 0<k) (b : Nat) : Cost (limit k b) (18*k+2) := by
  have x : 42*k≤2^(9*k) :=
    Nat.le_trans (short_nat hk (by omega)) (pow2 (by have := ell_le hk;omega))
  have z : (42*k-b)*(42*k) ≤ 2^(18*k) := by
    simpa only [show 9*k+9*k=18*k by omega] using mulPow (Nat.le_trans (Nat.sub_le _ _) x) x
  apply narrow
  rw [Nat.pow_add]
  have := Nat.two_pow_pos (18*k)
  omega

theorem limit_step (top : b≤42*k) (less : c<b) : 2^b*limit k b≤limit k c := by
  unfold limit
  rw [← Nat.pow_add]
  apply pow2
  have z := Nat.mul_le_mul_right (42*k) (show 42*k-b+1≤42*k-c by omega)
  rw [Nat.succ_mul] at z
  omega

theorem step_valid (hk : 0<k) (hb : b≤42*k) (hc : 17≤c)
    (len : 6*t+c=b) (ht : ell k≤t) :
    Step (2^b) (limit k b) (trials k) (blocks t) (2^c) (scales k) (path k) := by
  have l := ell_le hk
  refine ⟨Nat.two_pow_pos _,?_,pow2 hc,?_,Nat.two_pow_pos _,?_,?_⟩
  · unfold blocks
    rw [← Nat.pow_add,show 14+6*t+c=14+b by omega,Nat.pow_add]
  · have two : Cost 2 0 := Nat.le_refl _
    have big : Cost (2^b) (18*k) := (dimension_cost hk hb).up (by omega)
    have small : Cost (2^c) (18*k) := (dimension_cost hk (by omega)).up (by omega)
    have pair := two.mul (limit_cost hk b)
    have price := small.mul (big.mul (pair.pow (by decide : 2≤2^1)))
    have le := price.le
    apply Nat.lt_of_le_of_lt le
    unfold alphabet scales
    apply Nat.pow_lt_pow_right (by decide)
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · unfold trials blocks
    rw [← Nat.pow_succ']
    apply pow2
    have z := short_nat hk (show 60*k+2+1≤128*k by omega)
    exact Nat.le_trans z (Nat.le_trans (pow2 (by omega : 7+ell k≤14+6*t)) (by omega))
  · unfold scales path trials
    rw [← Nat.pow_add,← Nat.pow_succ']
    exact pow2 (by omega)

end PathWeaverFormal.Alternating
