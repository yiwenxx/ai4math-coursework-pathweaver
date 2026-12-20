import PathWeaverFormal.Roth.Embed

/-!
Quantitative Roth bound in integer form, and its lower bound for
Erdős 160. For every nonempty progression-free A in [0,M), the log
density loss is at least a constant times (log M)^(2/11), up to rounding.
-/
namespace PathWeaverFormal.Roth
open RothBudget FractionalConflict FiniteTables
variable {M N L : Nat} {A : Nat → Prop}

def bound : Nat := (coefficient overhead+1)^2*(2^128)^11

private theorem derive {C : Nat} (iteration : DensityIteration C) (p : 0<M) (free : ThreeFree M A) (l : 1≤L)
    (den : 12*M≤2^L*cnt (List.range M) A) :
    M.log2^2≤(coefficient C+1)^2*(2^128)^11*L^11 := by
  obtain ⟨b,q,hb,pq,size,small⟩ := bracket L l
  have start := Nat.le_trans den (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size))
  have top := terminal (by omega) pq (iteration M A b q p free hb pq start)
  have log : M.log2 ≤ (coefficient C+1)*q^11 := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    exact Nat.le_of_not_gt fun h => Nat.not_le_of_lt
      (Nat.pow_lt_pow_right (by decide : 1<2) h)
      (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt p)) top)
  apply Nat.le_trans (Nat.pow_le_pow_left log 2)
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 11 2,Nat.pow_mul,Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)

theorem quantitative (p : 0<M) (free : ThreeFree M A) (l : 1≤L)
    (den : 12*M≤2^L*cnt (List.range M) A) :
    M.log2^2≤bound*L^11 := derive density_iteration p free l den

theorem three_free (free : ThreeFree M A) (nonempty : 0<cnt (List.range M) A) :
    M.log2^2≤bound*(M.log2+5-(cnt (List.range M) A).log2)^11 := by
  let t := cnt (List.range M) A
  have u : t≤M := by simpa using cnt_le (List.range M) A
  have p := Nat.log2_self_le (Nat.ne_of_gt nonempty)
  have l : t.log2≤M.log2 := Nat.le_of_not_gt fun h => Nat.not_le_of_lt
    (Nat.lt_log2_self (n:=M)) (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.le_trans p u))
  have h : 1≤M.log2+5-t.log2 := by omega
  apply quantitative (Nat.lt_of_lt_of_le nonempty u) free h
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ p)
  rw [← Nat.pow_add,show M.log2+5-t.log2+t.log2=M.log2+5 by omega,
    show M.log2+5=M.log2+1+4 by omega,Nat.pow_add _ _ 4]
  have := Nat.lt_log2_self (n:=M)
  omega

theorem lower (p : 0<N) :
    N.log2^2 ≤ bound*((Jsp158.h N).log2+5)^11 :=
  RothBudget.consequence density_iteration p

#print axioms quantitative
#print axioms three_free
#print axioms lower
end PathWeaverFormal.Roth
