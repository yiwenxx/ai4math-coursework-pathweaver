import PathWeaverFormal.Roth.Refine.Slope

/-! The forward margin is available at every multiple of the basic width. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {A C D E I J K R S V d e i j v q W : Nat} {Z : Nat → Nat}

theorem forward (h : Wins Z A C K D d) (pa : 0<A)
    (lo : 8*W*((A+Z d)*(A+Z d))≤C*((A+Z d)*(A+Z d))+K)
    (pw : 0<W) (pq : 0<q) (cut : q≤Z d) (room : d+q*W≤D) :
    Z (d+q*W)<Z d+q := by
  apply Nat.lt_of_not_ge
  intro bad
  let I := A+Z d
  let J := I+q
  have pi : 0<I := Nat.add_pos_left pa _
  have p := away h pa room bad
  have a : I*I≤I*J := Nat.mul_le_mul_left _ (by unfold J;omega)
  have c := Nat.mul_le_mul_left C a
  have l : I*J≤2*(I*I) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold J I;omega)
  have z := Nat.mul_le_mul_left (4*W) l
  rw [show 4*W*(2*(I*I))=8*W*(I*I) by grind only] at z
  change 8*W*(I*I)≤C*(I*I)+K at lo
  have r := Nat.mul_le_mul_right q (show 4*W*(I*J)≤C*(I*J)+K by omega)
  rw [show 4*W*(I*J)*q=4*(q*W)*(I*J) by grind only] at r
  change (C*(I*J)+K)*q+d*(I*J)≤(d+q*W+1)*(I*J) at p
  have t := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.le_of_eq (Nat.add_mul (4*(q*W)) d (I*J)))
      (Nat.le_trans (Nat.add_le_add_right r _) p)) (Nat.mul_pos pi (by unfold J;omega))
  have := Nat.mul_pos pq pw
  omega

theorem backward (h : Wins Z A C K D d) (pa : 0<A)
    (inc : ∀ i j, i≤j → Z i≤Z j)
    (hi : C*((A+Z d)*(A+Z d))+K≤16*W*((A+Z d)*(A+Z d)))
    (he : e≤D) (cut : 4*q≤Z d) (room : e+64*(q*W)+1<d) :
    Z e+2*q≤Z d := by
  apply Nat.le_of_not_gt
  intro bad
  let I := A+Z d
  let J := A+Z e
  have pi : 0<I := Nat.add_pos_left pa _
  have pj : 0<J := Nat.add_pos_left pa _
  have inc' := inc e d (by omega)
  have eq := Nat.add_sub_of_le inc'
  let t := Z d-Z e
  have p := closer h pa he eq
  have a : I*I≤2*(I*J) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold I J;omega)
  have c := Nat.mul_le_mul_left C (Nat.mul_le_mul_left I (by unfold I J;omega : J≤I))
  have z := Nat.mul_le_mul_left (16*W) a
  rw [show 16*W*(2*(I*J))=32*W*(I*J) by grind only] at z
  change C*(I*I)+K≤16*W*(I*I) at hi
  have r := Nat.mul_le_mul (show C*(I*J)+K≤32*W*(I*J) by omega)
    (show t≤2*q by unfold t;omega)
  rw [show 32*W*(I*J)*(2*q)=64*(q*W)*(I*J) by grind only] at r
  change d*(I*J)≤(e+1)*(I*J)+(C*(I*J)+K)*t at p
  have le := Nat.le_trans p (Nat.add_le_add_left r _)
  rw [← Nat.add_mul _ _ (I*J)] at le
  have := Nat.le_of_mul_le_mul_right le (Nat.mul_pos pi pj)
  omega

structure Bend (Z : Nat → Nat) (A D W d : Nat) : Prop where
  height : 7*A≤8*Z d
  scale : D*A≤4096*(W*((A+Z d)*(A+Z d)))
  room : d+(A+Z d)*W≤D
  front : ∀ q, 0<q → q≤Z d → Z (d+q*W)<Z d+q
  back : ∀ q e, 4*q≤Z d → e+64*(q*W)+1<d → Z e+2*q≤Z d

end
end PathWeaverFormal.Roth.Restart.Refine
