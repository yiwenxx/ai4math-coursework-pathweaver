import PathWeaverFormal.Alternating.Batches.Layer

/-! Iterating a short run without rounding the number of children up
to a power of two at every layer. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Cascade

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {i j a l T : Nat}

def packet (t T j : Nat) := j*arity t T^j

def Run (k t T i j : Nat) := Tracked (dim k) (radius T (i+j*T)) (dim k) (radius T i)
    ((alphabet (labelBits k T i))^packet t T j)
    ((alphabet (guardBits k T))^j) (arity t T^j) (fan t^j)
    (2^precision k) (packet t T j*faults T i)

theorem packet_succ (t T j : Nat) :
    packet t T (j+1)=arity t T^(j+1)+packet t T j*arity t T := by
  rw [packet,packet,Nat.succ_mul,Nat.mul_assoc,←Nat.pow_succ,Nat.add_comm]

theorem startSize (t T j : Nat) : 2^(6*(j*T))≤arity t T^j := by
  rw [Nat.mul_left_comm,Nat.mul_comm j,Nat.pow_mul]
  exact Nat.pow_le_pow_left Plan.lower j

theorem piece (k i j T t : Nat) :
    alphabet (labelBits k T (i+j*T))≤alphabet (labelBits k T i)^(arity t T^j) := by
  rw [alphabet,alphabet,←Nat.pow_mul]
  apply pow2
  rw [show labelBits k T (i+j*T)=labelBits k T i+6*(j*T) by unfold labelBits;omega,
    Nat.pow_add]
  exact Nat.mul_le_mul_left _ (startSize ..)

theorem piece_faults (i j T t : Nat) :
    faults T (i+j*T)≤arity t T^j*faults T i := by
  rw [faults,show 6*(i+j*T)+28*T=6*(j*T)+(6*i+28*T) by omega,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (startSize ..)

namespace Plan
variable (p : Plan k t T)
include p

theorem run (cap : i+j*T≤2*k) : Run k t T i j := by
  induction j with
  | zero =>
    simp only [Run,packet,Nat.pow_zero,Nat.zero_mul,Nat.add_zero]
    exact identity _ _ _
  | succ j ih =>
    rw [Nat.succ_mul j T] at cap
    have a := (p.layer (by omega : i+j*T≤2*k)).compose (ih (by omega))
    rw [Nat.mul_comm (arity t T) (arity t T^j),Nat.mul_comm (fan t) (fan t^j),←Nat.pow_succ,
      ←Nat.pow_succ,←Nat.pow_succ',← Nat.pow_mul] at a
    unfold Run
    rw [Nat.succ_mul j T,←Nat.add_assoc]
    refine a.relax ?_ (Nat.le_refl _) ?_ (Nat.le_refl _)
    · rw [packet_succ,Nat.pow_add]
      apply Nat.mul_le_mul_right
      rw [Nat.add_assoc i,← Nat.succ_mul]
      exact piece .. 
    · rw [packet_succ,Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.add_assoc i,←Nat.succ_mul]
        exact piece_faults ..
      exact Nat.le_of_eq (by ac_rfl)

theorem packet_le (len : j≤t) : packet t T j≤2^(T+(6*(j*T)+1)) := by
  have a : j≤2^T := Nat.le_trans (Nat.le_trans len p.short) (Nat.le_of_lt Nat.lt_two_pow_self)
  exact mulPow a (p.few len)

theorem batch (cap : i+j*T≤2*k) (len : j≤t) :
    Tracked (dim k) (radius T (i+j*T)) (dim k) (radius T i)
      (alphabet (6*k+6*(i+j*T)+202*T)) (alphabet (12*k+21*T))
      (arity t T^j) (2^(6*T)) (2^precision k) (2^(6*(i+j*T)+30*T)) := by
  apply (p.run cap).relax _ _ _ (p.active len)
  · have v : Cost (alphabet (labelBits k T i)) (labelBits k T i) := Nat.le_refl _
    exact ((v.pow (p.packet_le len)).up (by unfold labelBits;have := p.pt;omega)).le
  · have v : Cost (alphabet (guardBits k T)) (guardBits k T) := Nat.le_refl _
    have a : j≤2^T := Nat.le_trans (Nat.le_trans len p.short) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact ((v.pow a).up (by unfold guardBits;omega)).le
  exact Nat.le_trans (mulPow (p.packet_le len) (Nat.le_refl (2^(6*i+28*T))))
    (pow2 (by have := p.pt;omega))

end Plan
end
end Batches
end PathWeaverFormal.Alternating
