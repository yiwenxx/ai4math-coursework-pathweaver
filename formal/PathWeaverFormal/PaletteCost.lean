import Init

/-!
Bit budgets of the form a · k^b · (1 + floor(log₂ k))^c.
All bounds concern natural numbers.
-/
namespace PathWeaverFormal.PaletteCost

def bits (k : Nat) := k.log2+1
def mono (k a b c : Nat) := a*k^b*(bits k)^c
def Price (k x a b c : Nat) : Prop := x≤2^mono k a b c
variable {k x y a b c d e f : Nat}

theorem mono_mul (k a b c d e f : Nat) :
    mono k a b c * mono k d e f = mono k (a*d) (b+e) (c+f) := by
  unfold mono
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem mono_le (pos : 0<k) (ad : a≤d) (be : b≤e) (cf : c≤f) :
    mono k a b c ≤ mono k d e f :=
  Nat.mul_le_mul (Nat.mul_le_mul ad (Nat.pow_le_pow_right pos be))
    (Nat.pow_le_pow_right (Nat.succ_pos _) cf)

theorem Price.le (h : Price k x a b c) : x ≤ 2^mono k a b c := h

theorem Price.raise (h : Price k x a b c) (pos : 0<k) (ad : a≤d) (be : b≤e) (cf : c≤f) :
    Price k x d e f := Nat.le_trans h.le (Nat.pow_le_pow_right (by decide) (mono_le pos ad be cf))

theorem Price.lower (h : Price k x a b c) (small : y≤x) : Price k y a b c :=
  Nat.le_trans small h.le

theorem Price.mul (h : Price k x a b c) (g : Price k y d e f) (pos : 0<k) :
    Price k (x*y) (a+d) (max b e) (max c f) := by
  have s := h.raise pos (Nat.le_refl _) (Nat.le_max_left b e) (Nat.le_max_left c f)
  have t := g.raise pos (Nat.le_refl _) (Nat.le_max_right b e) (Nat.le_max_right c f)
  apply Nat.le_trans (Nat.mul_le_mul s.le t.le)
  rw [← Nat.pow_add]
  unfold mono
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.le_refl _

theorem Price.plus (h : Price k x a b c) (pos : 0<k) : Price k (x+1) (a+1) b c := by
  have two : Price k 2 1 0 0 := by simp [Price,mono]
  have pow : 0<2^mono k a b c := Nat.pow_pos (by decide)
  have le : x+1≤2^mono k a b c * 2 := by have := h.le; omega
  have t : Price k (2^mono k a b c) a b c := Nat.le_refl _
  simpa using (t.mul two pos).lower le

theorem Price.pow (h : Price k x a b c) (eq : y=mono k d e f) :
    Price k (x^y) (a*d) (b+e) (c+f) := by
  apply Nat.le_trans (Nat.pow_le_pow_left h.le _)
  rw [← Nat.pow_mul,eq,mono_mul]
  exact Nat.le_refl _

theorem Price.pow_le (h : Price k x a b c) (le : y≤mono k d e f) :
    Price k (x^y) (a*d) (b+e) (c+f) := by
  apply Nat.le_trans (Nat.pow_le_pow_left h.le _)
  rw [← Nat.pow_mul,← mono_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)

theorem const (k : Nat) (h : x≤2^a) : Price k x a 0 0 := by simpa [Price,mono] using h

theorem base (k : Nat) : Price k k 1 0 1 := by
  simpa [Price,mono,bits] using Nat.le_of_lt (Nat.lt_log2_self (n := k))

theorem power (k a : Nat) : Price k (k^a) a 0 1 := by
  simpa using (base k).pow (show a=mono k a 0 0 by simp [mono])

theorem radix (k : Nat) : Price k (2^k) 1 1 0 := by simp [Price,mono]

theorem bits_le (k : Nat) : bits k ≤ k+1 := by
  have lt : k<2^k := Nat.lt_two_pow_self
  by_cases z : k=0
  · simp [z,bits]
  have le := Nat.log2_self_le z
  have h : k.log2≤k := Nat.le_of_not_gt fun t => Nat.not_le_of_lt lt
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt t)) le)
  exact Nat.succ_le_succ h

end PathWeaverFormal.PaletteCost
