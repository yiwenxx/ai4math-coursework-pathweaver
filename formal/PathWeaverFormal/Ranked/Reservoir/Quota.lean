import PathWeaverFormal.Ranked.Reservoir.Weight

/-!
Two counters for decreases of different strengths. All comparisons
use integer powers, including the stopping argument.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {a b i j m p : Nat}

def Quota (a d i m : Nat) := a^i*m≤(a-1)^i*2^d

namespace Quota
theorem start (h : m≤2^d) : Quota a d 0 m := by simpa [Quota] using h
theorem mono (q : Quota a d i m) (h : p≤m) : Quota a d i p :=
  Nat.le_trans (Nat.mul_le_mul_left _ h) q
theorem advance (q : Quota a d i m) (h : a*p≤(a-1)*m) : Quota a d (i+1) p := by
  rw [Quota,Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc, Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ q

theorem bound (q : Quota a d i m) (ha : 2≤a) (pos : 0<m) : i≤a*d := by
  have e : a-1+1=a := by omega
  have h := half (x:=a-1) (y:=1) (k:=a) (by omega) (by omega)
  rw [e] at h
  have hd := Nat.pow_le_pow_left h d
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at hd
  apply Nat.le_of_not_gt
  intro u
  have v : (a-1)^(i-a*d) < a^(i-a*d) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have x := Nat.mul_lt_mul_of_le_of_lt hd v (Nat.pow_pos (by omega))
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.mul_comm (2^d)] at x
  exact Nat.not_le_of_lt x (Nat.le_trans (Nat.le_mul_of_pos_right _ pos) q)
end Quota

theorem large_loss (hi : n+p≤m) (lo : m<4*p) : 4*n≤(4-1)*m ∧ n<m := by omega

theorem little_loss (hi : 2*n+p≤2*m) (lo : m<8*k*p) : 16*k*n≤(16*k-1)*m ∧ n<m := by
  have u := Nat.mul_le_mul_left (8*k) hi
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc (8*k) 2,
    Nat.mul_right_comm 8 k 2] at u
  have nz : p≠0 := by intro e;rw [e,Nat.mul_zero] at lo;omega
  change 16*k*n+8*k*p≤16*k*m at u
  rw [Nat.sub_mul,Nat.one_mul]
  omega

structure Budget (s k L d z : Nat) : Prop where
  pk : 0<k
  ps : 0<s
  pz : 0<z
  time : 2*d≤k
  left : (4*d+1)*L≤s
  right : (16*k*d+1)*s+(4*d+1)*(k*(L+1))+k*L≤z

def bill (s k L i j : Nat) := i*s+j*(k*(L+1))

theorem Budget.cap (h : Budget s k L d z) (weak : i≤16*k*d) (strong : j≤4*d) :
    (j+1)*L≤s ∧ bill s k L (i+1) (j+1)+k*L≤z := by
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ strong)) h.left,
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ weak))
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ strong))) _) h.right⟩

theorem bill_step (s k L i j : Nat) :
    bill s k L (i+1) j=bill s k L i j+s ∧
    bill s k L i (j+1)=bill s k L i j+k*(L+1) ∧
    bill s k L (i+1) (j+1)=bill s k L i j+s+k*(L+1) := by
  simp only [bill,Nat.succ_mul]
  omega

end
end PathWeaverFormal.Ranked.Reservoir
