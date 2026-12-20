import PathWeaverFormal.Roth.Density

/-! Rational probability measures and the peak budget used by the next sift. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n h : Nat}

/-- One integer denominator. The height may be any upper bound on the entries. -/
structure Source (n : Nat) where
  den : Nat
  height : Nat
  dp : 0<den
  hp : 0<height
  tab : G n → Nat
  ub : ∀ x, tab x≤height
  mu : G n → Real
  integral : ∀ x, (den:Real)*mu x=(tab x:Real)
  sum : whole mu=1

def Price (A : Source n) (B : Part n) (h : Nat) :=
  B.xs.length*A.height≤2^h*A.den

namespace Source

theorem dpos (A : Source n) : (0:Real)<A.den := R.natP A.dp

theorem mu0 (A : Source n) (x : G n) : 0≤A.mu x := by
  apply R.cancelL A.dpos
  rw [Semiring.mul_zero,A.integral]
  exact R.nat0 _

theorem point {A : Source n} {B : Part n} (p : Price A B h) (x : G n) :
    B.size*A.mu x≤dy h := by
  apply R.cancelR A.dpos
  rw [Semiring.mul_assoc,CommRing.mul_comm (A.mu x),A.integral]
  have z := dy.upper (Nat.le_trans (Nat.mul_le_mul_left _ (A.ub x)) p)
  rw [Semiring.natCast_mul] at z
  exact z

def start (A : Part n) : Source n where
  den := A.xs.length
  height := 1
  dp := A.pos
  hp := by decide
  tab x := if x ∈ A then 1 else 0
  ub x := by split <;> omega
  mu := A.mu
  integral x := by
    split
    · rename_i t; rw [Part.mem_mu t]; exact A.sw
    · rename_i t; rw [Part.out_mu t,Semiring.mul_zero,Semiring.natCast_zero]
  sum := A.sum_mu

theorem price_start {A B : Part n} (l : Loss B A h) : Price (start A) B h := by
  change B.xs.length*1≤_
  rw [Nat.mul_one];exact l

variable [NeZero n] {A B C : Part n}

/-- Multiplying the entries by |B| avoids rounding a rational peak. -/
theorem restart (peak : ∀ x, B.size*smooth A C x≤dy h) :
    ∃ D : Source n, D.mu=smooth A C ∧ Price D B h := by
  let u := A.xs.length*C.xs.length
  let m := fun x => B.xs.length*cnt C.xs (fun i => x+i ∈ A)
  have up : 0<u := Nat.mul_pos A.pos C.pos
  have eq (x) : (u:Real)*smooth A C x=(cnt C.xs (fun i => x+i ∈ A):Real) := by
    have f := level.count A C x
    unfold level at f
    unfold u
    rw [Semiring.natCast_mul]
    change A.size*C.size*smooth A C x=_
    rw [CommRing.mul_comm A.size,Semiring.mul_assoc,f,← Semiring.mul_assoc,C.sw,
      Semiring.one_mul]
  have e (x) : ((B.xs.length*u:Nat):Real)*smooth A C x=(m x:Real) := by
    unfold m
    rw [Semiring.natCast_mul,Semiring.mul_assoc,eq,Semiring.natCast_mul]
  have cap (x) : m x≤2^h*u := by
    apply dy.lower
    rw [← e,Semiring.natCast_mul,Semiring.mul_assoc,
      CommRing.mul_comm (u:Real),← Semiring.mul_assoc]
    exact R.mulR (peak x) (R.nat0 _)
  refine ⟨⟨B.xs.length*u,2^h*u,Nat.mul_pos B.pos up,Nat.mul_pos (Nat.two_pow_pos _) up,
    m,cap,smooth A C,e,smooth.sum _ _⟩,rfl,?_⟩
  exact Nat.le_of_eq (Nat.mul_left_comm _ _ _)

end Source

def F (A : Source n) (B : Part n) (t : G n) := B.size*corr A.mu t

theorem F_nonneg (A : Source n) (B : Part n) (t : G n) : 0≤F A B t :=
  R.mul0 B.s0 (sm.nonneg (fun _ _ => R.mul0 (A.mu0 _) (A.mu0 _)))

theorem F_le {A : Source n} {B : Part n} (p : Price A B h) (t : G n) :
    F A B t≤dy h := by
  unfold F corr
  rw [←sm.mul]
  calc
    _ ≤ whole (fun i => A.mu i*dy h) := sm.le (fun i _ => by
      rw [CommRing.mul_comm B.size,Semiring.mul_assoc,CommRing.mul_comm _ B.size]
      exact R.mulL (Source.point p _) (A.mu0 _))
    _ = _ := by rw [whole,sm.right,show sm (space n) A.mu=1 from A.sum,Semiring.one_mul]

def cross (A : Source n) (B X Y : Part n) := X.avg (fun x => Y.avg (fun y => F A B (x-y)))
def energy (A : Source n) (B X : Part n) := cross A B X X
def moment (A : Source n) (B X Y : Part n) (v : Nat) :=
  X.avg (fun x => Y.avg (fun y => F A B (x-y)^v))

theorem cross_nonneg (A : Source n) (B X Y : Part n) : 0≤cross A B X Y :=
  Part.avg_lo (fun _ _ => Part.avg_lo (fun _ _ => F_nonneg _ _ _))

theorem moment_one (A : Source n) (B X Y : Part n) : moment A B X Y 1=cross A B X Y := by
  simp only [moment,cross,Semiring.pow_one]

theorem energy_cap {A : Source n} {B : Part n} (p : Price A B h) (X : Part n) :
    energy A B X≤dy h :=
  Part.avg_hi (fun _ _ => Part.avg_hi (fun _ _ => F_le p _))

def smoothSum (A : Source n) (X : Part n) (t : G n) := X.avg (fun x => A.mu (t+x))


variable [NeZero n]

theorem cross_eq (A : Source n) (B X Y : Part n) :
    cross A B X Y=B.size*whole (fun z => smoothSum A X z*smoothSum A Y z) := by
  have eq (x y : G n) : F A B (x-y)=B.size*whole (fun z => A.mu (z+x)*A.mu (z+y)) := by
    unfold F corr
    rw [← sm.shift x (fun i => A.mu i*A.mu (i-(x-y)))]
    apply congrArg (B.size*·)
    exact sm.eq (fun i _ => by rw [show i+x-(x-y)=i+y by grind only])
  simp only [cross,eq,whole,Part.avg_mul,Part.avg_sm,Part.avg_right,smoothSum]

theorem cauchy (A : Source n) (B X Y : Part n) :
    cross A B X Y * cross A B X Y ≤ energy A B X * energy A B Y := by
  have t := R.mulL (sm.cauchy (space n) (smoothSum A X) (smoothSum A Y)) (R.sq B.size)
  simp only [energy,cross_eq,whole]
  grind only

end
end PathWeaverFormal.Roth.Restart
