import PathWeaverFormal.EmpiricalTables

/-!
Integer power means. In the tilted inequality a weight at x can be
arbitrarily thinned below f(x)^v, with no loss other than its total mass.
-/
namespace PathWeaverFormal.PowerMean
open Shell Empirical
variable {α : Type} {x y z a b c d v : Nat}

private theorem order_swap (left : a≤b) (right : c≤d) : a*d + b*c ≤ a*c + b*d := by
  obtain ⟨k,rfl⟩ := Nat.le.dest left
  have := Nat.mul_le_mul_left k right
  rw [Nat.add_mul,Nat.add_mul]
  omega

private theorem swap (x y v : Nat) :
    x*y^v + y*x^v ≤ x*x^v + y*y^v := by
  rcases Nat.le_total x y with l|l
  · exact order_swap l (Nat.pow_le_pow_left l _)
  · rw [Nat.add_comm,Nat.add_comm (x*x^v)]
    exact order_swap l (Nat.pow_le_pow_left l _)

theorem young (x y v : Nat) :
    (v+1)*x*y^v ≤ x^(v+1)+v*y^(v+1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h := Nat.mul_le_mul_right y ih
    rw [Nat.add_mul (x^(v+1)),Nat.mul_assoc v,Nat.mul_assoc _ (y^v),
      ← Nat.pow_succ,← Nat.pow_succ y (v+1)] at h
    change (v+1)*x*y^(v+1) ≤ x^(v+1)*y + v*y^(v+1+1) at h
    have eq : x^(v+1)*y + x*y^(v+1) ≤ x^(v+1+1)+y^(v+1+1) := by
      rw [Nat.mul_comm _ y,Nat.add_comm,@Nat.pow_succ' x (v+1),@Nat.pow_succ' y (v+1)]
      exact swap x y (v+1)
    rw [Nat.succ_mul (v+1),Nat.add_mul ((v+1)*x),Nat.succ_mul v (y^(v+1+1))]
    omega

private theorem thinned (v : Nat) (cap : z≤y^v) :
    (v+1)*x*z ≤ x^(v+1)+(v*y)*z := by
  have h := young x y v
  rw [@Nat.pow_succ' y v,← Nat.mul_assoc v y] at h
  by_cases le : (v+1)*x ≤ v*y
  · exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_add_left _ _)
  · have := order_swap (Nat.le_of_not_ge le) cap
    omega

theorem tilt (f g : α → Nat) (xs : List α) (hv : 0<v)
    (cap : ∀ x ∈ xs, g x ≤ f x^v) :
    total xs g ^ (v+1) ≤ xs.length * total xs (fun x => f x*g x)^v := by
  let A := total xs (fun x => f x*g x)
  let B := total xs g
  by_cases empty : B=0
  · change B^(v+1) ≤ _
    rw [empty,Nat.zero_pow (by omega)];exact Nat.zero_le _
  have pa : 0<A := by
    apply Classical.byContradiction
    intro h
    have eq : B ≤ total xs (fun _ => 0) := by
      apply sum_on
      intro x hx
      have e := single_le hx (fun x => f x*g x)
      change f x*g x≤A at e
      by_cases fp : f x=0
      · have l := cap x hx
        rw [fp,Nat.zero_pow (by omega)] at l
        exact l
      · exact Nat.le_of_not_gt (fun pg =>
          h (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) pg) e))
    simp [total_const] at eq
    exact empty eq
  have point (x : α) (hx : x ∈ xs) :
      ((v+1)*A*B^v)*g x ≤ A^(v+1)+(v*B^(v+1))*(f x*g x) := by
    have step : B^v*g x ≤ (B*f x)^v := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (cap _ hx)
    apply Nat.le_trans _ (Nat.le_trans (thinned (x := A) v step) _)
    · exact Nat.le_of_eq (Nat.mul_assoc _ _ _)
    · apply Nat.le_of_eq
      rw [Nat.pow_succ B]
      ac_rfl
  have step := sum_on xs _ _ point
  rw [total_mul,total_add,total_const,total_mul] at step
  change (v+1)*A*B^v*B ≤ xs.length*A^(v+1)+v*B^(v+1)*A at step
  rw [Nat.mul_assoc _ (B^v),← Nat.pow_succ,Nat.mul_right_comm,
    Nat.succ_mul,Nat.add_mul] at step
  change B^(v+1)≤xs.length*A^v
  apply Nat.le_of_mul_le_mul_right _ pa
  rw [Nat.mul_assoc,← Nat.pow_succ]
  rw [Nat.add_comm (xs.length * _)] at step
  exact Nat.le_of_add_le_add_left step

theorem mean (xs : List α) (f : α → Nat) (v : Nat) :
    total xs f^(v+1) ≤ xs.length^v*total xs (fun x => f x^(v+1)) := by
  let B := xs.length
  let A := total xs f
  by_cases p : B=0
  · have e := List.eq_nil_of_length_eq_zero p
    simp [e,total]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero p)
  have l := total_mono xs (fun x => young (B*f x) A v)
  have eq (x : α) : (v+1)*(B*f x)*A^v = ((v+1)*A^v*B)*f x := by ac_rfl
  simp only [eq,Nat.mul_pow,total_mul,total_add,total_const] at l
  change (v+1)*A^v*B*A ≤ B^(v+1)*_ + v*(B*A^(v+1)) at l
  rw [Nat.mul_right_comm _ B,Nat.mul_assoc _ (A^v),← Nat.pow_succ,
      Nat.succ_mul,Nat.add_mul (v*_)] at l
  rw [Nat.add_comm (B^(v+1)*_),show v*(B*A^(v+1))=v*A^(v+1)*B by ac_rfl] at l
  have h : A^(v+1)*B ≤ B^(v+1)*total xs (fun x => f x^(v+1)) :=
    Nat.le_of_add_le_add_left l
  change B*A^(v+1) ≤ B*(B^v*_)
  rw [Nat.mul_comm B,← Nat.mul_assoc B,← Nat.pow_succ']
  exact h

theorem choose (xs : List α) (f g : α → Nat) (pos : 0<xs.length)
    (ok : total xs f ≤ total xs g) : ∃ x ∈ xs, f x ≤ g x := by
  apply Classical.byContradiction
  intro no
  have h : total xs (fun x => g x+1) ≤ total xs f := by
    apply sum_on
    intro x hx
    exact Nat.lt_of_not_ge (fun l => no ⟨x,hx,l⟩)
  rw [total_add,total_const,Nat.mul_one] at h
  omega

#print axioms tilt
#print axioms mean
end PathWeaverFormal.PowerMean
