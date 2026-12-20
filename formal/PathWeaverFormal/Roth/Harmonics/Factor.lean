import PathWeaverFormal.Roth.Harmonics.Greedy

/-! A common multiple absorbs the small integer coefficient in every relation. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m p q a b d t j : Nat} [NeZero n] {r : Primitive n} {x k : G n} {s : Real}

variable {xs ys : List (G n)} {V Z W : Part n} {u H c : Nat}

def common : Nat → Nat
 | 0 => 1
 | i+1 => (i+1)*common i

omit [NeZero n] in
theorem common_pos (m : Nat) : 0<common m := by
  induction m with
  | zero => exact Nat.lt_succ_self _
  | succ i ih => exact Nat.mul_pos (Nat.succ_pos _) ih

omit [NeZero n] in
theorem divides_common (pd : 0<d) (le : d≤m) : d ∣ common m := by
  induction m with
  | zero => omega
  | succ i ih =>
    rw [common]
    by_cases h : d=i+1
    · rw [h];exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

omit [NeZero n] in
theorem common_bound {y : Nat} (le : m≤y) : common m≤y^m := by
  induction m with
  | zero => rw [common,Nat.pow_zero];exact Nat.le_refl _
  | succ i ih => rw [common,Nat.pow_succ'];exact Nat.mul_le_mul le (ih (by omega))

def factor (u : Nat) := common (2^depth u)

omit [NeZero n] in
theorem factor_le (hb : 8≤b) (hu : u≤fineMesh b) : factor u≤2^(256*b) := by
  have a : depth u*2^depth u≤2^(depth u+depth u) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
  have e : depth u+depth u≤4+digits b := by unfold depth fineMesh at *;omega
  have g := Nat.le_trans a (Nat.pow_le_pow_right (by decide) e)
  rw [Nat.pow_add] at g
  have := digits_price hb
  apply Nat.le_trans (common_bound (Nat.le_refl _))
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit [NeZero n] in
theorem pow_depth (hb : 8≤b) (hu : u≤fineMesh b) : 2^depth u≤2^(256*b) := by
  have := mesh_le hb
  exact Nat.pow_le_pow_right (by decide) (by unfold depth;omega)

theorem pass_factor {i K j : Nat} {y : G n} (pi : 0<i) (lift : x=(m:G n)*y)
    (div : i ∣ m) (lim : m≤2^K) (on : r.gap ((↑i:G n)*k) y≤rad (j+K)) : r.gap k x≤rad j := by
  obtain ⟨w,e⟩ := div
  have sm : w≤2^K := Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ pi)
    (Nat.le_of_eq e.symm)) lim
  have val : x=(↑w:G n)*((↑i:G n)*y) := by
    rw [lift,e,Nat.mul_comm,Semiring.natCast_mul,Semiring.mul_assoc]
  rw [CommRing.mul_comm (↑i:G n) k,swap_gap] at on
  rw [val]
  apply le_trans (mul_gap r ((↑i:G n)*y) k w)
  apply le_trans (R.mulL on (R.nat0 w))
  exact rad.budget (j:=j) sm (Nat.le_refl _)

theorem scale_up (hb : 8≤b) (hu : u≤fineMesh b) {i : Nat} (pi : 0<i) (li : i<2^depth u)
    {y : G n} (lift : x=(↑(factor u):G n)*y)
    (on : r.gap ((↑i:G n)*k) y≤rad (10+u+256*b)) : r.gap k x≤eps u := by
  exact pass_factor (j:=10+u) (K:=256*b) pi lift (divides_common pi (Nat.le_of_lt li))
    (factor_le hb hu) on

end
end PathWeaverFormal.Roth.Restart.Harmonics
