import PathWeaverFormal.Roth.Cluster.Rounds

/-! Two one-sided estimates at a maximizer of a rational function of the score. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {A C D E I J K R S V d e i j v q W : Nat} {Z : Nat → Nat}

/-- The quotient stands for the decreasing term in the penalty. -/
def Wins (Z : Nat → Nat) (A C K D d : Nat) :=
  ∀ e, e≤D → C*Z e + (d+K/(A+Z d)) ≤ C*Z d + (e+K/(A+Z e))

theorem best (Z : Nat → Nat) (A C K D : Nat) : ∃ d, d≤D ∧ Wins Z A C K D d :=
  Tilted.best (fun t => C*Z t) (fun t => t+K/(A+Z t)) D

theorem quotient_mono (K : Nat) (hi : 0<I) (l : I≤J) : K/J ≤ K/I := by
  apply (Nat.le_div_iff_mul_le hi).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.mul_div_le _ _)

theorem away (h : Wins Z A C K D d) (pa : 0<A) (he : e≤D)
    (b : Z d+q≤Z e) :
    (C*((A+Z d)*(A+Z d+q)) + K)*q + d*((A+Z d)*(A+Z d+q)) ≤
      (e+1)*((A+Z d)*(A+Z d+q)) := by
  let I := A+Z d
  let J := I+q
  have pos : 0<I := Nat.add_pos_left pa _
  have low := Nat.mul_le_mul_left C b
  have high : K/(A+Z e)≤K/J := quotient_mono K (by unfold J;omega)
    (by unfold J I;omega)
  rw [Nat.mul_add] at low
  have t := h e he
  have cost : C*q+d+K/I≤e+K/J := by unfold I at *;omega
  have p := Nat.mul_le_mul_right (I*J) cost
  have w := Nat.mul_le_mul_right J (Nat.le_of_eq (Nat.div_add_mod K I).symm)
  have u := Nat.mul_le_mul_right J (Nat.le_of_lt (Nat.mod_lt K pos))
  have z := Nat.mul_le_mul_left I (Nat.mul_div_le K J)
  rw [Nat.add_mul,Nat.mul_right_comm I,Nat.mul_comm (I*J)] at w
  rw [←Nat.mul_assoc,Nat.mul_comm (I*J)] at z
  rw [Nat.add_mul _ _ (I*J),Nat.add_mul _ _ (I*J),Nat.add_mul _ _ (I*J),Nat.mul_right_comm C q (I*J)] at p
  change (C*(I*J)+K)*q+d*(I*J)≤(e+1)*(I*J)
  rw [Nat.add_mul _ _ q,Nat.succ_mul e]
  have eq : K*J=I*K+K*q := by unfold J;rw [Nat.mul_add,Nat.mul_comm K I]
  omega

theorem closer (h : Wins Z A C K D d) (pa : 0<A) (he : e≤D)
    (b : Z e+q=Z d) :
    d*((A+Z d)*(A+Z e)) ≤
      (e+1)*((A+Z d)*(A+Z e))+(C*((A+Z d)*(A+Z e))+K)*q := by
  let I := A+Z d
  let J := A+Z e
  have pos : 0<I := Nat.add_pos_left pa _
  have eq : I=J+q := by unfold I J;omega
  have t := h e he
  rw [← b,Nat.mul_add] at t
  rw [b] at t
  have cost : d+K/I ≤ e+K/J+C*q := by unfold I J;omega
  have p := Nat.mul_le_mul_right (I*J) cost
  have w := Nat.mul_le_mul_right J (Nat.le_of_eq (Nat.div_add_mod K I).symm)
  have u := Nat.mul_le_mul_right J (Nat.le_of_lt (Nat.mod_lt K pos))
  have z := Nat.mul_le_mul_left I (Nat.mul_div_le K J)
  rw [Nat.add_mul,Nat.mul_right_comm I,Nat.mul_comm (I*J)] at w
  rw [←Nat.mul_assoc,Nat.mul_comm (I*J)] at z
  rw [Nat.add_mul _ _ (I*J),Nat.add_mul _ _ (I*J),Nat.add_mul _ _ (I*J),Nat.mul_right_comm C q (I*J)] at p
  change d*(I*J)≤(e+1)*(I*J)+(C*(I*J)+K)*q
  rw [Nat.succ_mul e,Nat.add_mul _ _ q]
  have eq' : I*K=K*J+K*q := by rw [eq,Nat.add_mul,Nat.mul_comm J,Nat.mul_comm q]
  omega

end
end PathWeaverFormal.Roth.Restart.Refine
