import PathWeaverFormal.Roth.Restart.Source

/-! Two private acceptance indices, one common translation. The table has constant row sums. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables Sift
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n L v : Nat} {A : Source n} {B X Y : Part n}
namespace Tests

abbrev Trial (n : Nat) := G n × Nat × Nat
def pool (A : Source n) := grid (space n) (grid (List.range A.height) (List.range A.height))
def left (A : Source n) (x : G n) (s : Trial n) := s.2.1<A.tab (s.1+x)
def right (A : Source n) (x : G n) (s : Trial n) := s.2.2<A.tab (s.1+x)
def score (A : Source n) := joint (pool A) (left A) (right A)
def a (A : Source n) := A.height*A.den
def b (A : Source n) (B : Part n) := A.height*A.height*B.xs.length

theorem ap (A : Source n) : 0<a A := Nat.mul_pos A.hp A.dp
theorem bp (A : Source n) (B : Part n) : 0<b A B :=
  Nat.mul_pos (Nat.mul_pos A.hp A.hp) B.pos
theorem cost (p : Price A B L) : b A B≤2^L*a A := by
  unfold b a
  rw [Nat.mul_assoc,Nat.mul_comm A.height B.xs.length,Nat.mul_left_comm (2^L)]
  exact Nat.mul_le_mul_left _ p

private theorem stepCount (x y : Nat) : cnt (List.range x) (fun i => i<y) = min x y := by
  induction x with
  | zero => simp [cnt]
  | succ x ih =>
    rw [List.range_succ,cnt_append,ih,cnt_cons]
    have z : cnt [] (fun i => i<y)=0 := rfl
    rw [z]; split <;> omega

private theorem block (A : Source n) (P Q : Nat → Prop) :
    cnt (grid (List.range A.height) (List.range A.height)) (fun z => P z.1 ∧ Q z.2) =
    cnt (List.range A.height) P * cnt (List.range A.height) Q := by
  rw [← length_pick,pick_grid,grid_length,length_pick,length_pick]

private theorem count (A : Source n) (P : Trial n → Prop) :
    (cnt (pool A) P:Real) =
      whole (fun z => (cnt (grid (List.range A.height) (List.range A.height))
        (fun s => P (z,s)):Real)) := by
  rw [← sm.indicator,pool,sm.grid_sum]
  simp only [sm.indicator]

variable [NeZero n]

private theorem row (A : Source n) (x : G n) :
    whole (fun z => (A.height:Real)*(A.tab (z+x):Real))=(a A:Real) := by
  unfold whole a
  simp only [← A.integral,sm.mul,Semiring.natCast_mul]
  have h := sm.shift x A.mu
  unfold whole at h
  rw [h,show sm (space n) A.mu=1 from A.sum,Semiring.mul_one]

theorem lhs (A : Source n) (x : G n) : cnt (pool A) (left A x)=a A := by
  have l (z : G n) : cnt (grid (List.range A.height) (List.range A.height))
      (fun s : Nat × Nat => left A x (z,s)) = A.height*A.tab (z+x) := by
    have h := block A (fun i => i<A.tab (z+x)) (fun _ => True)
    simp only [and_true,stepCount,Nat.min_eq_right (A.ub _),cnt_const,ite_true,List.length_range] at h
    exact h.trans (Nat.mul_comm _ _)
  have e := count A (left A x)
  simp only [l,Semiring.natCast_mul] at e
  have t := e.trans (row A x)
  exact Nat.le_antisymm (R.nat_le.mp (le_of_eq t)) (R.nat_le.mp (le_of_eq t.symm))

theorem rhs (A : Source n) (x : G n) : cnt (pool A) (right A x)=a A := by
  have l (z : G n) : cnt (grid (List.range A.height) (List.range A.height))
      (fun s : Nat × Nat => right A x (z,s)) = A.height*A.tab (z+x) := by
    have h := block A (fun _ => True) (fun i => i<A.tab (z+x))
    simp only [true_and,stepCount,Nat.min_eq_right (A.ub _),cnt_const,ite_true,List.length_range] at h
    exact h
  have e := count A (right A x)
  simp only [l,Semiring.natCast_mul] at e
  have t := e.trans (row A x)
  exact Nat.le_antisymm (R.nat_le.mp (le_of_eq t)) (R.nat_le.mp (le_of_eq t.symm))

def wt (A : Source n) := (A.den:Real)⁻¹
def multiplier (A : Source n) (B : Part n) := B.size*(wt A*wt A)

omit [NeZero n] in
theorem mp (A : Source n) (B : Part n) : 0<multiplier A B :=
  R.mulP B.sp (R.mulP (R.invP A.dpos) (R.invP A.dpos))

omit [NeZero n] in
theorem sw (A : Source n) : (A.den:Real)*wt A=1 :=
  Field.mul_inv_cancel (Ne.symm (ne_of_lt A.dpos))

theorem formula (A : Source n) (B : Part n) (x y : G n) :
    F A B (x-y) = multiplier A B * (score A (x,y):Real) := by
  let P := fun s => left A x s ∧ right A y s
  have l (z : G n) : cnt (grid (List.range A.height) (List.range A.height))
      (fun s => P (z,s)) = A.tab (z+x)*A.tab (z+y) := by
    have h := block A (fun i => i<A.tab (z+x)) (fun i => i<A.tab (z+y))
    rw [stepCount,stepCount,Nat.min_eq_right (A.ub _),Nat.min_eq_right (A.ub _)] at h
    exact h
  have e := count A P
  simp only [l,Semiring.natCast_mul,← A.integral] at e
  change _ = multiplier A B * (cnt (pool A) P:Real)
  unfold F corr multiplier
  rw [e,← sm.shift x,Semiring.mul_assoc]
  apply congrArg (B.size*·)
  rw [whole,whole,← sm.mul]
  apply sm.eq
  intro z _
  rw [show z+x-(x-y)=z+y by grind only]
  have := sw A
  grind only
end Tests
end
end PathWeaverFormal.Roth.Restart
