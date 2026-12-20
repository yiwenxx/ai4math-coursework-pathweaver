import PathWeaverFormal.Roth.Refine.Volume

/-!
Integer forms of the fourth-power bound for Roth's theorem and Erdős 160.
All logarithms are binary and rounded down. No external density estimates enter.
-/
namespace PathWeaverFormal.Roth.Restart.Refine
open Cluster FractionalConflict FiniteTables Jsp158
set_option exponentiation.threshold 512
variable {M N L b : Nat} {A : Nat → Prop}

theorem volume (p : 0<M) (free : ThreeFree M A) (hb : 8≤b)
    (size : 12*M≤2^(base b^2)*cnt (List.range M) A) : M≤2^volumeCost b :=
  volume_with method (final_bound hb) (modest hb) p free hb size

def constant : Nat := 2^354*(2^512)^4
def estimate (L : Nat) := constant*digits (L.log2+8)*(L.log2+8)*L^4+1

theorem quantitative : IntervalBound (fun x L => x≤estimate L) := by
  intro M N L A p free l den npos nm
  obtain ⟨b,hb,small,size,upper⟩ := bracket L l
  have start := Nat.le_trans den (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size))
  have top := volume p free hb start
  have num : N≤2^(volumeCost b+1) := by
    rw [Nat.pow_succ]
    exact Nat.le_trans nm (Nat.mul_le_mul_right 2 top)
  have log : N.log2≤volumeCost b+1 := Nat.le_of_not_gt fun h => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) h)
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt npos)) num)
  apply Nat.le_trans log (Nat.add_le_add_right _ 1)
  have eq : volumeCost b=2^352*2^digits (digits b)*2^digits b*(base b^2)^4 := by
    simp only [volumeCost,base,← Nat.pow_mul,← Nat.pow_add]
    congr 1;omega
  rw [eq]
  have a := Nat.le_trans (digits_price hb) (Nat.mul_le_mul_left 2 small)
  have c : 2^digits (digits b)≤2*digits (L.log2+8) := by
    rw [show digits (digits b)=(digits b).log2+1 by rfl,Nat.pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.le_trans
      (Nat.log2_self_le (by unfold digits;omega)) (Cluster.monotone _ _ small))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ c) a)
    (Nat.pow_le_pow_left upper _))
  rw [Nat.mul_pow,constant,show 354=352+2 by decide,Nat.pow_add 2 352,
    show (2:Nat)^2=2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem three_free (free : ThreeFree M A) (nonempty : 0<cnt (List.range M) A) :
    M.log2≤estimate (M.log2+5-(cnt (List.range M) A).log2) :=
  from_subset (R:=fun x L => x≤estimate L) quantitative free nonempty

theorem lower (pos : 0<N) : N.log2≤estimate ((h N).log2+5) :=
  from_coloring (R:=fun x L => x≤estimate L) quantitative pos

#print axioms three_free
#print axioms lower
end PathWeaverFormal.Roth.Restart.Refine
