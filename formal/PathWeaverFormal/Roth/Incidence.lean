import PathWeaverFormal.Roth.LocalCorrelation
import PathWeaverFormal.Sifting

/-!
The real moments of F are rescaled integer moments of a joint incidence
table. This connects the local high-moment argument to both sifting lemmas.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical Sift FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n v L : Nat} {A B X Y : Part n}

def cross (A B X Y : Part n) := X.avg (fun x => Y.avg (fun y => F A B (x-y)))
def energy (A B X : Part n) := cross A B X X
def moment (A B X Y : Part n) (v : Nat) :=
  X.avg (fun x => Y.avg (fun y => F A B (x-y)^v))

theorem cross_nonneg (A B X Y : Part n) : 0≤cross A B X Y :=
  Part.avg_lo (fun _ _ => Part.avg_lo (fun _ _ => F_nonneg _ _ _))

theorem moment_one (A B X Y : Part n) : moment A B X Y 1=cross A B X Y := by
  simp only [moment,cross,Semiring.pow_one]

theorem energy_le (A B X : Part n) : energy A B X≤B.size*A.wt :=
  Part.avg_hi (fun _ _ => Part.avg_hi (fun _ _ => F_le _ _ _))

theorem pair_sum (X Y : Part n) (f : G n → G n → Real) :
    (X.size*Y.size)*X.avg (fun x => Y.avg (f x)) =
      sm X.xs (fun x => sm Y.xs (f x)) := by
  rw [CommRing.mul_comm X.size,Semiring.mul_assoc,Part.mean,← sm.mul]
  simp only [Part.mean]

namespace Incidence
variable [NeZero n]
def test (A : Part n) (x i : G n) := i+x ∈ A
def score (A : Part n) := joint (space n) (test A) (test A)
def pairs (X Y : Part n) := grid X.xs Y.xs
def multiplier (A B : Part n) := B.size*(A.wt*A.wt)
def count (A X Y : Part n) (v : Nat) := Sift.moment X.xs Y.xs (score A) v

omit [NeZero n] in
theorem mp (A B : Part n) : 0<multiplier A B :=
  R.mulP B.sp (R.mulP A.wp A.wp)

omit [NeZero n] in
theorem size (X Y : Part n) : (↑(pairs X Y).length:Real)=X.size*Y.size := by
  rw [pairs,grid_length,Semiring.natCast_mul];rfl

theorem uniform (A : Part n) (x : G n) : cnt (space n) (test A x)=A.xs.length := by
  have h := sm.shift x (fun i => if i ∈ A then (1:Real) else 0)
  unfold whole at h
  rw [sm.indicator,sm.indicator,A.count] at h
  exact Nat.le_antisymm (R.nat_le.mp (le_of_eq h)) (R.nat_le.mp (le_of_eq h.symm))

theorem formula (A B : Part n) (x y : G n) :
    F A B (x-y) = multiplier A B * (score A (x,y):Real) := by
  unfold F corr multiplier
  rw [← sm.shift x,Semiring.mul_assoc]
  apply congrArg (B.size*·)
  have e : (score A (x,y):Real) =
      whole (fun i => @ite Real (test A x i ∧ test A y i) (propDecidable _) 1 0) :=
    (sm.indicator (K := Real) (space n) (fun i => test A x i ∧ test A y i)).symm
  rw [e,← sm.mul]
  apply sm.eq
  intro i _
  rw [show i+x-(x-y)=i+y by grind only]
  by_cases p : i+x ∈ A <;> by_cases q : i+y ∈ A <;>
    simp [Part.mu,test,p,q,Semiring.mul_zero,Semiring.zero_mul,Semiring.mul_one]

theorem scaled (A B X Y : Part n) (v : Nat) :
    (X.size*Y.size)*moment A B X Y v =
      multiplier A B^v * (count A X Y v:Real) := by
  unfold moment count Sift.moment
  rw [pair_sum X Y (fun x y => F A B (x-y)^v),sm.cast,sm.grid_sum,← sm.mul]
  apply sm.eq
  intro x _
  rw [← sm.mul]
  apply sm.eq
  intro y _
  rw [formula,CommSemiring.mul_pow,R.cast_pow]

theorem first (A B X Y : Part n) :
    (X.size*Y.size)*cross A B X Y =
      multiplier A B * (Shell.total (pairs X Y) (score A):Real) := by
  have h := scaled A B X Y 1
  simp only [moment_one,Semiring.pow_one,count,Sift.moment] at h
  exact h

theorem power (A B X Y : Part n) (hv : 0<v) :
    cross A B X Y ^ v ≤ moment A B X Y v := by
  cases v with
  | zero => omega
  | succ v =>
    let m := X.size*Y.size
    let c := multiplier A B
    have h := R.nat_le.mpr (PowerMean.mean (pairs X Y) (score A) v)
    rw [R.cast_pow,Semiring.natCast_mul,R.cast_pow,size] at h
    change (Shell.total (pairs X Y) (score A):Real)^(v+1) ≤
      m^v*(count A X Y (v+1):Real) at h
    apply R.cancelL (R.powP (R.mulP X.sp Y.sp) (v+1))
    rw [← CommSemiring.mul_pow,first,CommSemiring.mul_pow]
    apply le_trans (R.mulL h (R.pow0 (le_of_lt (mp A B)) (v+1)))
    rw [show c^(v+1)*(m^v*(count A X Y (v+1):Real))=
        m^v*(c^(v+1)*(count A X Y (v+1):Real)) by grind only]
    unfold c m
    rw [← scaled,← Semiring.mul_assoc,← Semiring.pow_succ]
    exact le_refl _

theorem scheme (hv : 0<v) (h : 1≤moment A B X Y v) :
    Scheme X.xs Y.xs (space n) (test A) (test A) A.xs.length B.xs.length v := by
  refine ⟨X.pos,Y.pos,A.pos,B.pos,hv,fun x _ => uniform _ _,fun y _ => uniform _ _,?_⟩
  apply R.nat_le.mp
  simp only [Semiring.natCast_mul,R.cast_pow]
  change X.size*Y.size*(A.size^v*A.size^v) ≤ B.size^v*(count A X Y v:Real)
  have eq : (A.size^v*A.size^v)*multiplier A B^v=B.size^v := by
    rw [← CommSemiring.mul_pow,← CommSemiring.mul_pow]
    apply congrArg (· ^ v)
    unfold multiplier
    rw [show A.size*A.size*(B.size*(A.wt*A.wt))=
      B.size*(A.size*A.wt)*(A.size*A.wt) by grind only,A.sw,Semiring.mul_one,Semiring.mul_one]
  rw [← eq,Semiring.mul_assoc _ (multiplier A B^v),← scaled,CommRing.mul_comm (X.size*Y.size)]
  exact R.mulL (by have := R.mulL h (R.mul0 X.s0 Y.s0);grind only)
    (R.sq _)

theorem ordinary {X' Y' : Part n}
    (num : count A X Y v*(pairs X' Y').length^v ≤
      2*(pairs X Y).length*(Shell.total (pairs X' Y') (score A))^v) (B : Part n) :
    moment A B X Y v ≤ 2*cross A B X' Y'^v := by
  have h := R.nat_le.mpr num
  simp only [Semiring.natCast_mul,R.cast_pow,size] at h
  let M := X.size*Y.size
  let N := X'.size*Y'.size
  let c := multiplier A B
  let R' := (Shell.total (pairs X' Y') (score A):Real)
  change (count A X Y v:Real)*N^v ≤ 2*M*R'^v at h
  apply R.cancelL (R.mulP X.sp Y.sp)
  apply R.cancelR (R.powP (R.mulP X'.sp Y'.sp) v)
  rw [scaled,Semiring.mul_assoc]
  apply le_trans (R.mulL h (R.pow0 (le_of_lt (mp A B)) v))
  change c^v*(2*M*R'^v) ≤ M*(2*cross A B X' Y'^v)*N^v
  have e : N*cross A B X' Y'=c*R' := first _ _ _ _
  rw [show c^v*(2*M*R'^v)=2*M*(c*R')^v by rw [CommSemiring.mul_pow];grind only,
    ← e,CommSemiring.mul_pow]
  exact le_of_eq (by grind only)

theorem rare {p : G n × G n}
    (h : (2:Real)^(32:Nat)*F A B (p.1-p.2)^v ≤ moment A B X Y v) :
    low X.xs Y.xs (score A) v p := by
  unfold low
  rw [grid_length]
  apply R.nat_le.mp
  simp only [Semiring.natCast_mul,R.cast_pow]
  change X.size*Y.size*((2:Real)^(32:Nat)*(score A p:Real)^v)≤(count A X Y v:Real)
  have a := R.mulL h (R.mul0 X.s0 Y.s0)
  rw [scaled,formula,CommSemiring.mul_pow] at a
  apply R.cancelL (R.powP (mp A B) v)
  apply le_trans _ a
  exact le_of_eq (by grind only)

omit [NeZero n] in
theorem enough {a b s t : Nat} (pa : 0<a) (size : b≤2^L*a)
    (ok : Large a b v s t) : s≤2^(L*v+2)*t := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := v) pa)
  apply Nat.le_trans ok
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left size v)))
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_add]
  exact Nat.le_of_eq (by change 4 * (2^(L*v)*a^v)*t=2^(L*v)*4*t*a^v;ac_rfl)

end Incidence
end
end PathWeaverFormal.Roth
