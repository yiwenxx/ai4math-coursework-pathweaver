import PathWeaverFormal.Alternating.Batches.Link

/-! Projection dimensions and a uniform bound for a short run of
expansions. T controls the radix, t the maximum batch length. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Cascade

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {i j a l T : Nat}

def parts (T : Nat) := 2^(6*T)
def arity (t T : Nat) := parts T + parts T/(4*t)
def fan (t : Nat) := 16*t

structure Plan (k t T : Nat) : Prop where
  large : 4≤k
  pos : 0<t
  fit : T=t*ell k
  cap : T≤k
  enough : k≤t*(t*T)

namespace Plan
variable (p : Plan k t T)
include p

theorem low : ell k≤T := by rw [p.fit];exact Nat.le_mul_of_pos_left _ p.pos
theorem short : t≤T := by rw [p.fit];exact Nat.le_mul_of_pos_right _ (ell_pos _)
theorem pk : 0<k := Nat.lt_of_lt_of_le (by decide) p.large
theorem pt : 0<T := Nat.lt_of_lt_of_le p.pos p.short
theorem turns : 0<fan t := Nat.mul_pos (by decide) p.pos

omit p in
theorem lower : parts T≤arity t T := Nat.le_add_right _ _
omit p in
theorem upper : arity t T+1≤2^(6*T+2) := by
  have h := Nat.div_le_self (parts T) (4*t)
  rw [Nat.pow_add]
  unfold arity
  change _≤parts T*4
  have e : 0<parts T := Nat.two_pow_pos _
  omega

theorem expansion : arity t T + fan t*parts T ≤ fan t*arity t T := by
  have h : 8*t≤parts T := by
    have e : t≤2^T := Nat.le_trans p.short (Nat.le_of_lt Nat.lt_two_pow_self)
    exact Nat.le_trans (mulPow (show 8≤2^3 by decide) e) (pow2 (by have := p.pt;omega))
  have a := Nat.div_add_mod (parts T) (4*t)
  have b := Nat.mod_lt (parts T) (by have := p.pos;omega : 0<4*t)
  have c := Nat.div_le_self (parts T) (4*t)
  unfold arity fan
  rw [Nat.mul_add,show 16*t=4*(4*t) by omega,Nat.mul_assoc 4 (4*t) (parts T/(4*t))]
  omega

theorem few (len : j≤t) : arity t T^j≤2^(6*(j*T)+1) := by
  let r := parts T
  let e := r/(4*t)
  have z : 4*t*e≤r := Nat.mul_div_le _ _
  have a (i) (hi : i≤t) : (2*t)*(r+e)^i≤(2*t+i)*r^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
      rw [Nat.mul_right_comm,←Nat.mul_assoc _ (r^i),Nat.mul_right_comm _ (r^i)]
      rw [show 2*t+(i+1)=2*t+i+1 by omega]
      apply Nat.mul_le_mul_right
      rw [Nat.mul_add,Nat.succ_mul (2*t+i)]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2*t+i≤4*t)) z) _
  have u := a j len
  have c : 0<t := p.pos
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*t)
  apply Nat.le_trans u
  rw [Nat.pow_succ',Nat.mul_left_comm 6 j T,Nat.mul_comm j, Nat.pow_mul,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right (r^j) (by omega)

theorem active (len : j≤t) : fan t ^ j ≤ 2^(6*T) := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.le_trans p.short p.cap))
    (times (by decide : 16≤2^4) k)
  apply Nat.le_trans (Nat.pow_le_pow_left v j)
  rw [←Nat.pow_mul,p.fit]
  have b := Nat.mul_le_mul_right j (show 1≤ell k from ell_pos _)
  have h := Nat.mul_le_mul_left (ell k) len
  rw [Nat.one_mul] at b
  rw [Nat.mul_comm t]
  exact pow2 (by rw [Nat.add_mul];omega)

end Plan
end
end Batches
end PathWeaverFormal.Alternating
