import PathWeaverFormal.Roth.Restart.Tests

/-! A translation-invariant incidence table. Right-hand tests may include any finite average of shifts. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables Sift
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

structure Panel (n : Nat) (τ : Type) where
  pool : List τ
  left : G n → τ → Prop
  right : G n → τ → Prop
  a : Nat
  b : Nat
  ap : 0<a
  bp : 0<b
  lhs : ∀ x, cnt pool (left x)=a
  rhs : ∀ y, cnt pool (right y)=a
  value : G n → Real
  c : Real
  cp : 0<c
  norm : (a:Real)*(a:Real)*c=(b:Real)
  joint_value : ∀ x y, value (x-y)=c*(joint pool left right (x,y):Real)

namespace Panel
open Incidence (pairs)
variable {n L v l : Nat} {τ : Type} {X Y : Part n} {M : Real}
variable (A : Panel n τ)

def valid (L : Nat) := A.b≤2^L*A.a
def score := joint A.pool A.left A.right
def mean (X Y : Part n) := X.avg (fun x => Y.avg (fun y => A.value (x-y)))
def moment (X Y : Part n) (v : Nat) := X.avg (fun x => Y.avg (fun y => A.value (x-y)^v))

theorem formula (x y : G n) : A.value (x-y)=A.c*(A.score (x,y):Real) := A.joint_value x y
theorem nonneg [NeZero n] (x : G n) : 0≤A.value x := by
  have h := formula A x 0
  rw [show x-0=x by grind only] at h
  exact h.symm ▸ R.mul0 (le_of_lt A.cp) (R.nat0 _)

theorem moment_one (X Y : Part n) : A.moment X Y 1=A.mean X Y := by
  simp only [moment,mean,Semiring.pow_one]

def tally (X Y : Part n) (v : Nat) :=
  Sift.moment X.xs Y.xs (A.score) v

theorem scaled (X Y : Part n) (v : Nat) :
    (X.size*Y.size)*A.moment X Y v =
      A.c^v * (A.tally X Y v:Real) := by
  unfold moment tally Sift.moment
  rw [pair_sum X Y (fun x y => A.value (x-y)^v),sm.cast,sm.grid_sum,← sm.mul]
  apply sm.eq
  intro x _
  rw [← sm.mul]
  apply sm.eq
  intro y _
  rw [formula,CommSemiring.mul_pow,R.cast_pow]

theorem first (X Y : Part n) :
    (X.size*Y.size)*A.mean X Y =
      A.c * (Shell.total (pairs X Y) (A.score):Real) := by
  have h := scaled A X Y 1
  simp only [moment_one,Semiring.pow_one,tally,Sift.moment] at h
  exact h

theorem power (X Y : Part n) (hv : 0<v) :
    A.mean X Y ^ v ≤ A.moment X Y v := by
  cases v with
  | zero => omega
  | succ v =>
    let m := X.size*Y.size
    let c := A.c
    have h := R.nat_le.mpr (PowerMean.mean (pairs X Y) (A.score) v)
    rw [R.cast_pow,Semiring.natCast_mul,R.cast_pow,Incidence.size] at h
    change (Shell.total (pairs X Y) (A.score):Real)^(v+1) ≤
      m^v*(A.tally X Y (v+1):Real) at h
    apply R.cancelL (R.powP (R.mulP X.sp Y.sp) (v+1))
    rw [← CommSemiring.mul_pow,first,CommSemiring.mul_pow]
    apply le_trans (R.mulL h (R.pow0 (le_of_lt A.cp) (v+1)))
    rw [show c^(v+1)*(m^v*(A.tally X Y (v+1):Real))=
        m^v*(c^(v+1)*(A.tally X Y (v+1):Real)) by grind only]
    unfold c m
    rw [← scaled,← Semiring.mul_assoc,← Semiring.pow_succ]
    exact le_refl _

theorem scheme (hv : 0<v) (h : 1≤A.moment X Y v) :
    Scheme X.xs Y.xs A.pool A.left A.right A.a A.b v := by
  refine ⟨X.pos,Y.pos,A.ap,A.bp,hv,fun x _ => A.lhs _,fun y _ => A.rhs _,?_⟩
  apply R.nat_le.mp
  simp only [Semiring.natCast_mul,R.cast_pow]
  change X.size*Y.size*((A.a:Real)^v*(A.a:Real)^v) ≤ (A.b:Real)^v*(A.tally X Y v:Real)
  have eq : ((A.a:Real)^v*(A.a:Real)^v)*A.c^v=(A.b:Real)^v := by
    rw [← CommSemiring.mul_pow,← CommSemiring.mul_pow]
    apply congrArg (· ^ v)
    exact A.norm
  rw [← eq,Semiring.mul_assoc _ (A.c^v),← scaled,CommRing.mul_comm (X.size*Y.size)]
  exact R.mulL (by have := R.mulL h (R.mul0 X.s0 Y.s0);grind only) (R.sq _)

theorem ordinary {X' Y' : Part n}
    (num : A.tally X Y v*(pairs X' Y').length^v ≤
      2*(pairs X Y).length*(Shell.total (pairs X' Y') (A.score))^v) :
    A.moment X Y v ≤ 2*A.mean X' Y'^v := by
  have h := R.nat_le.mpr num
  simp only [Semiring.natCast_mul,R.cast_pow,Incidence.size] at h
  let M := X.size*Y.size
  let N := X'.size*Y'.size
  let c := A.c
  let R' := (Shell.total (pairs X' Y') (A.score):Real)
  change (A.tally X Y v:Real)*N^v ≤ 2*M*R'^v at h
  apply R.cancelL (R.mulP X.sp Y.sp)
  apply R.cancelR (R.powP (R.mulP X'.sp Y'.sp) v)
  rw [scaled,Semiring.mul_assoc]
  apply le_trans (R.mulL h (R.pow0 (le_of_lt A.cp) v))
  change c^v*(2*M*R'^v) ≤ M*(2*A.mean X' Y'^v)*N^v
  have e : N*A.mean X' Y'=c*R' := first _ _ _
  rw [show c^v*(2*M*R'^v)=2*M*(c*R')^v by rw [CommSemiring.mul_pow];grind only,
    ← e,CommSemiring.mul_pow]
  exact le_of_eq (by grind only)

theorem keep_rows {s : Fin v → τ}
    (size : A.valid L)
    (ok : Eligible X.xs Y.xs A.left A.right A.a A.b s) :
    ∃ X' Y' : Part n, Retains L v X X' ∧ Retains L v Y Y' ∧
      rects X.xs Y.xs A.left A.right s = pairs X' Y' := by
  let x := X.keep (Sift.kept A.left s) (large_pos A.ap X.pos ok.1)
  let y := Y.keep (Sift.kept A.right s) (large_pos A.ap Y.pos ok.2)
  exact ⟨x,y,⟨sub_pick _ _,Incidence.enough A.ap size ok.1⟩,
    ⟨sub_pick _ _,Incidence.enough A.ap size ok.2⟩,rfl⟩

theorem sift_mean (hv : 0<v) (size : A.valid L)
    (big : 1≤A.moment X Y v) :
    ∃ X' Y' : Part n, Retains L v X X' ∧ Retains L v Y Y' ∧
      A.moment X Y v ≤ 2*A.mean X' Y'^v := by
  obtain ⟨s,_,ok,le⟩ := Sift.high_mean (A.scheme hv big)
  obtain ⟨a,b,ha,hb,e⟩ := A.keep_rows size ok
  rw [e] at le
  exact ⟨a,b,ha,hb,A.ordinary le⟩

end Panel
end
end PathWeaverFormal.Roth.Restart
