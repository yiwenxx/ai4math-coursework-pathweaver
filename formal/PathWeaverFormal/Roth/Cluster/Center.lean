import PathWeaverFormal.Roth.Cluster.Extract

/-! Centering the autocorrelation at the barycenter of one witness set. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n : Nat} [NeZero n] {S : Source n} {B X Y Z : Part n} {M : Real}

def raw (S : Source n) (B : Part n) (x i : G n) := Real.sqrt B.size*S.mu (i+x)
def centered (S : Source n) (B X : Part n) (x i : G n) :=
  raw S B x i-X.avg (fun y => raw S B y i)
def profile (S : Source n) (B X : Part n) (x : G n) :=
  X.avg (fun y => F S B (x-y))
def defect (S : Source n) (B X : Part n) (x y : G n) :=
  F S B (x-y)-profile S B X x-profile S B X y+energy S B X

theorem uncentered (S : Source n) (B : Part n) (x y : G n) :
    gram (space n) (raw S B) (raw S B) x y=F S B (x-y) := by
  unfold gram F corr
  rw [← sm.shift x,← sm.mul]
  apply sm.eq
  intro i _
  have h := Real.sqrt_sq B.s0
  rw [show i+x-(x-y)=i+y by grind only]
  unfold raw
  grind only

theorem one_side (S : Source n) (B X : Part n) (x y : G n) :
    gram (space n) (raw S B) (centered S B X) x y=F S B (x-y)-profile S B X x := by
  unfold gram centered
  simp only [show ∀ u v w : Real, u*(v-w)=u*v-u*w by intros;grind only,← Part.avg_mul,sm.sub,← Part.avg_sm]
  change gram (space n) (raw S B) (raw S B) x y -
    X.avg (fun z => gram (space n) (raw S B) (raw S B) x z)=_
  simp only [uncentered,profile]

theorem both_sides (S : Source n) (B X : Part n) (x y : G n) :
    gram (space n) (centered S B X) (centered S B X) x y=defect S B X x y := by
  have h : gram (space n) (centered S B X) (centered S B X) x y =
      gram (space n) (raw S B) (centered S B X) x y -
      X.avg (fun z => gram (space n) (raw S B) (centered S B X) z y) := by
    unfold gram
    conv => lhs;arg 2;ext i;lhs;unfold centered
    simp only [show ∀ u v w : Real, (u-v)*w=u*w-v*w by intros;grind only,← Part.avg_right,sm.sub,← Part.avg_sm]
  have flip (z : G n) : F S B (z-y)=F S B (y-z) := by
    rw [←uncentered,←uncentered]
    exact sm.eq (fun _ _ => CommRing.mul_comm ..)
  rw [h]
  simp only [one_side,Part.avg_sub]
  have u := X.avg_eq (f:=fun z => F S B (z-y)) (g:=fun z => F S B (y-z)) (fun z _ => flip z)
  unfold defect energy cross profile
  grind only

theorem psd (S : Source n) (B X Y : Part n) : nonnegPowers Y (defect S B X) := by
  intro v
  simpa only [both_sides] using powers (space n) (centered S B X) Y v

def tail (S : Source n) (B X Z Y : Part n) (v : Nat) :=
  mean Z Y (fun x y => (F S B (x-y)-profile S B X x)^v)

theorem tail_bound (S : Source n) (B X Z Y : Part n) (v : Nat) (c : Real) :
    2*(c^v*tail S B X Z Y v) ≤ moment S B Z Z v +
      (c*c)^v*mean Y Y (fun x y => defect S B X x y^v) := by
  simpa only [both_sides,one_side,uncentered,tail,moment,mean]
    using compare (space n) (raw S B) (centered S B X) Z Y v c

end
end PathWeaverFormal.Roth.Restart.Cluster
