import PathWeaverFormal.Alternating.Balanced.Budget

/-!
Writing q = floor(log₂ floor(log₂ N)), the extra factor on log₂ h
is O(q³ (1+log₂ q)^(2/3)). All logarithms in the theorem are integer.
-/
namespace PathWeaverFormal.Alternating.Balanced
open Classical FiniteTables Shell DigitPalette Routes Spread Batches Cascade
set_option exponentiation.threshold 512
variable {k N q : Nat}

def scale (k : Nat) := digits k+12*k

theorem at_scale (hk : 4≤k) (cap : N≤alphabet (scale k)) :
    Jsp158.h N≤alphabet (priceAt k+2) := by
  have pk : 0<k := by omega
  have ds := digits_le hk
  have odd : radixAt k%2=1 := by
    have pos := Nat.two_pow_pos (digits k)
    unfold radixAt
    generalize 2^(digits k)=i at *
    cases i with
    | zero => omega
    | succ i => rw [Nat.pow_succ];omega
  have size : 4*N≤2^trials k := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
    rw [show 4=2^2 by decide,alphabet,← Nat.pow_add,trials,Nat.pow_add 2 (60*k)]
    have := Nat.two_pow_pos (60*k)
    have := pow2 (by unfold scale;omega : scale k≤60*k)
    exact pow2 (by omega)
  have big : N≤(radixAt k)^dim k := by
    apply Nat.le_trans cap
    rw [alphabet,scale,Nat.pow_add,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  apply Nat.le_trans (Palette.h_le (scheme hk) odd big size)
  have h := (tiny (by decide : 8≤2^3)).pow (Nat.le_refl (2^(12*k)))
  have d := dimension_cost pk (by omega : 12*k≤42*k)
  have p : Cost (radixAt k-1) (digits k) := by
    unfold radixAt;rw [Nat.add_sub_cancel];exact Nat.le_refl _
  have z := (d.mul (p.pow (by decide : 2≤2^1))).succ
  have a : Cost (alphabet (priceAt k)) (priceAt k) := Nat.le_refl _
  rw [Nat.add_comm 1]
  have := ell_le pk
  exact ((h.mul z).mul (a.mul a)).up (by unfold priceAt;omega)

private theorem next (k : Nat) : ell (k+1)≤ell k+1 := by
  have h := log_le (show k+1≤2^ell k from Nat.lt_log2_self)
  exact Nat.add_le_add_right h 1

private theorem mono (h : k≤q) : ell k≤ell q := by
  by_cases z : k=0
  · rw [z];exact ell_pos q
  have p := Nat.le_trans (Nat.log2_self_le z) h
  exact Nat.add_le_add_right ((Nat.le_log2 (show q≠0 by omega)).mpr p) 1

private theorem bracket (hq : 128≤q) :
    ∃ k, 4≤k ∧ k≤q ∧ q<scale k ∧ scale k≤q+23 := by
  suffices ∀ n, n≤q → q<scale n → ∃ k, 4≤k ∧ k≤q ∧ q<scale k ∧ scale k≤q+23 by
    exact this q (Nat.le_refl _) (by unfold scale;omega)
  intro n
  induction n with
  | zero =>
    intro _ bad
    have h : scale 0≤128 := by decide
    omega
  | succ n ih =>
    intro hn high
    by_cases ok : q<scale n
    · exact ih (by omega) ok
    have h := next n
    have s := Nat.le_trans (mono h) (next (ell n))
    have c : ell (n+1) ≤ n+1 := ell_le (by omega)
    have b := ell_le (ell_pos (n+1))
    refine ⟨n+1,?_,hn,high,?_⟩ <;> unfold scale digits at * <;> omega

theorem logarithmic (large : 128≤N.log2.log2) :
    (Jsp158.h N).log2^3 ≤ N.log2^2 * (2^483*N.log2.log2^9*(ell N.log2.log2)^2) := by
  let q := N.log2.log2
  obtain ⟨k,hk,kq,hi,lo⟩ := bracket large
  have cap : N≤alphabet (scale k) := by
    have b := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=N.log2)) (pow2 hi)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (pow2 b)
  have ok := at_scale hk cap
  have pos : N.log2≠0 := by intro z;rw [z] at large;contradiction
  have a : 2^ell k≤2*q := by
    rw [ell,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (by omega)) kq)
  have b : 2^ell (ell k)≤2*ell q := by
    rw [show ell (ell k)=(ell k).log2+1 by rfl,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (ell_pos k))) (mono kq))
  have z : 2^(472+9*ell k+2*ell (ell k)) ≤ 2^483*q^9*(ell q)^2 := by
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm 9 (ell k),Nat.mul_comm 2 (ell (ell k)),
      Nat.pow_mul,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 9))
      (Nat.pow_le_pow_left b 2))
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc (2^472) (2^9),← Nat.pow_add,
        ← Nat.mul_assoc _ (2^2) ((ell q)^2), Nat.mul_right_comm (2^(472+9)) (q^9),← Nat.pow_add]
    exact Nat.le_refl _
  apply Nat.le_trans (Nat.pow_le_pow_left (log_le ok) 3)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le pos) 2))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ z)
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  apply pow2
  change (priceAt k+2)*3≤q*2+(472+9*ell k+2*ell (ell k))
  change scale k≤q+23 at lo
  unfold scale digits at lo
  unfold priceAt
  omega

#print axioms at_scale
#print axioms logarithmic
end PathWeaverFormal.Alternating.Balanced
