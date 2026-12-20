import PathWeaverFormal.Roth.Cluster.Profile

/-! Choosing a wide plateau with a simultaneous bound on all backward slopes. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Shell
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Width
variable {f : Nat → Nat} {n k i j d : Nat}

def gap (f : Nat → Nat) (w i : Nat) := f i-f (i-w)

theorem tick (f : Nat → Nat) (n : Nat) :
    total (List.range (n+1)) f=total (List.range n) f+f n := by
  simp [total,List.range_succ]

theorem one (inc : ∀ i j, i≤j → f i≤f j) (n : Nat) :
    total (List.range n) (gap f 1)≤f (n-1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tick,gap,Nat.add_sub_cancel]
    have := inc (n-1) n (by omega)
    omega

theorem width_sum (inc : ∀ i j, i≤j → f i≤f j) (w n : Nat) :
    total (List.range n) (gap f w) ≤ w * f n := by
  induction w with
  | zero =>
    change total (List.range n) (fun i => f i - f (i-0)) ≤ _
    simp [total_const]
  | succ w ih =>
    let h (i : Nat) := f (i-w)
    have g := one (f:=h) (fun i j l => inc _ _ (by omega)) n
    have a : h (n-1)≤f n := inc _ _ (by omega)
    have step (i) : gap f (w+1) i≤gap f w i+gap h 1 i := by
      simp only [gap,h, Nat.sub_sub, Nat.add_comm 1 w]
      omega
    apply Nat.le_trans (total_mono _ step)
    rw [total_add,Nat.succ_mul]
    omega

/-- Scaled sum of dyadic backward averages. The scale is 2^k. -/
def back (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => gap f 1
  | k+1 => fun i => 2*back f k i + gap f (2^(k+1)) i

theorem back_sum (inc : ∀ i j, i≤j → f i≤f j) (k n : Nat) :
    total (List.range n) (back f k) ≤ (k+1)*2^k*f n := by
  induction k with
  | zero => simpa only [back,Nat.pow_zero] using width_sum inc 1 n
  | succ k ih =>
    rw [back,total_add,total_mul]
    have t := width_sum inc (2^(k+1)) n
    rw [Nat.succ_mul (k+1),Nat.add_mul _ _ (f n),Nat.pow_succ']
    rw [Nat.pow_succ'] at t
    rw [show (k+1)*(2*2^k)*f n=2*((k+1)*2^k*f n) by ac_rfl]
    omega

theorem back_bound (inc : ∀ i j, i≤j → f i≤f j) (hi : j≤i) (len : i-j≤2^k) :
    2^k*(f i-f j) ≤ 2*(i-j)*back f k i := by
  induction k with
  | zero =>
    by_cases e : i=j
    · simp [e]
    have r : i-j=1 := by omega
    rw [back,gap,show i-1=j by omega,r];omega
  | succ k ih =>
    rw [Nat.pow_succ'] at len ⊢
    rw [back,Nat.mul_assoc 2 (2^k)]
    dsimp only
    by_cases l : i-j≤2^k
    · apply Nat.le_trans (Nat.mul_le_mul_left 2 (ih l))
      rw [Nat.mul_left_comm 2 (2*(i-j))]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    · rw [← Nat.mul_assoc 2 (2^k)]
      apply Nat.mul_le_mul (by omega)
      have u := inc (i-2^(k+1)) j (by rw [Nat.pow_succ'];omega)
      simp only [gap];omega

end Width

end
end PathWeaverFormal.Roth.Restart.Cluster
