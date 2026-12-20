import PathWeaverFormal.Roth.Restart.Sift

/-! Adjoining a random translation to a test leaves the ratio of row size to ambient size unchanged. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables Sift
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Panel
variable {n h : Nat} {τ : Type} [NeZero n] {A : Panel n τ}

def move (A : Panel n τ) (u : G n) : Panel n τ where
  pool := A.pool
  left x := A.left (x+u)
  right := A.right
  a := A.a
  b := A.b
  ap := A.ap
  bp := A.bp
  lhs _ := A.lhs _
  rhs := A.rhs
  value x := A.value (x+u)
  c := A.c
  cp := A.cp
  norm := A.norm
  joint_value x y := by
    rw [show x-y+u=x+u-y by grind only]
    exact A.formula _ _

omit [NeZero n] in
private theorem rows (A : Panel n τ) (X : Part n) (f : G n → G n → τ → Prop)
    (pass : ∀ i x, cnt A.pool (f i x)=A.a) (x : G n) :
    cnt (grid X.xs A.pool) (fun p => f p.1 x p.2) = X.xs.length*A.a := by
  suffices q : (cnt (grid X.xs A.pool) (fun p => f p.1 x p.2):Real)=(X.xs.length*A.a:Nat) from
    Nat.le_antisymm (R.nat_le.mp (le_of_eq q)) (R.nat_le.mp (le_of_eq q.symm))
  rw [← sm.indicator,sm.grid_sum]
  simp only [sm.indicator,pass,sm.const,Semiring.natCast_mul]

def mix (A : Panel n τ) (X : Part n) (v : G n → G n) : Panel n (G n × τ) where
  pool := grid X.xs A.pool
  left x p := A.left x p.2
  right y p := A.right (y+v p.1) p.2
  a := X.xs.length*A.a
  b := X.xs.length*A.b
  ap := Nat.mul_pos X.pos A.ap
  bp := Nat.mul_pos X.pos A.bp
  lhs := rows A X (fun _ => A.left) (fun _ => A.lhs)
  rhs := rows A X (fun i y => A.right (y+v i)) (fun _ _ => A.rhs _)
  value x := X.avg (fun i => A.value (x-v i))
  c := X.wt*A.c
  cp := R.mulP X.wp A.cp
  norm := by
    simp only [Semiring.natCast_mul]
    have z : (X.xs.length:Real)*X.wt=1 := X.sw
    have := A.norm
    grind only
  joint_value x y := by
    unfold joint
    rw [← sm.indicator,sm.grid_sum]
    simp only [show ∀ i, x-y-v i=x-(y+v i) by intro i;grind only,A.joint_value,
      Part.avg,sm.mul,← Semiring.mul_assoc,sm.indicator]
    rfl

theorem mix_valid (p : A.valid h) (X : Part n) (v : G n → G n) :
    (A.mix X v).valid h := by
  change X.xs.length*A.b≤2^h*(X.xs.length*A.a)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ p

end Panel
end
end PathWeaverFormal.Roth.Restart
