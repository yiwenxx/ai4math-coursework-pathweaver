import PathWeaverFormal.Roth.Cluster.Select

/-! A supporting line with two slopes buys a constant fraction of the starting score. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Tilted
theorem best (F C : Nat → Nat) (D : Nat) :
    ∃ d, d≤D ∧ ∀ r, r≤D → F r+C d≤F d+C r := by
  induction D with
  | zero => exact ⟨0,Nat.le_refl _,fun i h => by rw [Nat.eq_zero_of_le_zero h];exact Nat.le_refl _⟩
  | succ D ih =>
    obtain ⟨d,l,h⟩ := ih
    by_cases b : F (D+1)+C d≤F d+C (D+1)
    · exact ⟨d,by omega,fun i p => by
        by_cases z : i=D+1
        · rwa [z]
        exact h i (by omega)⟩
    · exact ⟨D+1,Nat.le_refl _,fun i p => by
        by_cases z : i=D+1
        · rw [z];exact Nat.le_refl _
        have := h i (by omega)
        omega⟩

variable {Z : Nat → Nat} {A E D R T v V S U : Nat}
theorem line (inc : ∀ i j, i≤j → Z i≤Z j)
    (high : V≤v) (pa : 0<A) (pt : 0<T) (pr : 0<R)
    (width : T*(S*v)*4=R) (budget : 8*E≤R*A)
    (len : D=E+32*A*(S*v)) (slope : 262144*R≤v*U)
    (start : A≤Z E) (stop : Z D<4*A) :
    ∃ d e, 7*A≤8*Z d ∧ Window Z 0 D S V 8192 U d e v := by
  let C (x : Nat) := x+T*(x-E)
  let w := S*v
  have we : w≤T*w := Nat.le_mul_of_pos_left _ pt
  have cut : T*w*4=R := width
  have ed : E≤D := by omega
  obtain ⟨d,dd,upper⟩ := best (fun x => R*Z x) C D
  have h := upper E ed
  rw [show C E=E by simp [C]] at h
  have first : 7*A≤8*Z d := by
    apply Nat.le_of_mul_le_mul_left _ pr
    rw [Nat.mul_left_comm R 7,Nat.mul_left_comm R 8]
    have m := Nat.mul_le_mul_left R start
    omega
  have dd' : T*(d-E)≤R*(4*A) := by
    have := Nat.mul_le_mul_left R (Nat.le_trans (inc d D dd) (Nat.le_of_lt stop))
    have := Nat.mul_le_mul_left R start
    unfold C at h
    omega
  have cap : d+w≤D := by
    have small : d-E≤16*A*w := by
      apply Nat.le_of_mul_le_mul_left _ pt
      apply Nat.le_trans dd'
      rw [← cut];exact Nat.le_of_eq (by grind only)
    have := Nat.le_mul_of_pos_left w pa
    rw [Nat.mul_assoc 16] at small
    rw [Nat.mul_assoc 32] at len
    unfold w at *;omega
  have stable : Z (d+w)=Z d := by
    have q := upper _ cap
    have u := Nat.mul_le_mul_left T (show d+w-E≤d-E+w by omega)
    rw [Nat.mul_add] at u
    have up := inc d (d+w) (by omega)
    apply Nat.le_antisymm _ up
    apply Nat.le_of_not_gt
    intro no
    have z := Nat.mul_le_mul_left R no
    rw [Nat.mul_succ] at z
    unfold C at q
    omega
  refine ⟨d,d+w,first,inc _ _ (Nat.zero_le _),cap,high,Nat.le_refl _,stable,?_⟩
  intro t pos
  let L := t*(v*U)
  have lg : 262144*(R*t)≤L := by
    have := Nat.mul_le_mul_right t slope
    rw [Nat.mul_assoc,Nat.mul_comm (v*U)] at this
    exact this
  have := Nat.le_mul_of_pos_right R pos
  by_cases small : d+w+1≤L
  · exact Or.inl small
  let r := d+w+1-L
  have rd : r≤d := by unfold r;omega
  have q := upper r (by omega)
  have := Nat.mul_le_mul_left T (show r-E≤d-E by omega)
  refine Or.inr ⟨r,by omega,by change d+w+1≤r+L;unfold r;omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ pr
  rw [Nat.mul_add,Nat.mul_left_comm R (16*8192)]
  unfold C at q
  unfold r at *
  omega

end Tilted
end
end PathWeaverFormal.Roth.Restart.Cluster
