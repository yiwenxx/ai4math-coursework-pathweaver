import PathWeaverFormal.Roth.Selection

/-! Energy comparison in physical space. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {α : Type} {n : Nat}

theorem sm.cauchy (xs : List α) (f g : α → Real) :
    sm xs (fun i => f i*g i)*sm xs (fun i => f i*g i) ≤
    sm xs (fun i => f i*f i)*sm xs (fun i => g i*g i) := by
  let b := sm xs (fun i => f i*g i)
  let a := sm xs (fun i => f i*f i)
  let c := sm xs (fun i => g i*g i)
  have h : 2*(b*b)≤a*c+c*a := by
    unfold a b c
    rw [sm.product,sm.product _ _ (fun i => f i*f i),sm.product _ _ (fun i => g i*g i),
      ← sm.mul,← sm.add]
    apply sm.le
    intro i _
    rw [← sm.mul,← sm.add]
    apply sm.le
    intro j _
    have := R.sq (f i*g j-g i*f j)
    grind only
  change b*b≤a*c
  grind only

theorem Part.avg_sm (X : Part n) (ys : List α) (f : G n → α → Real) :
    X.avg (fun x => sm ys (f x))=sm ys (fun y => X.avg (fun x => f x y)) := by
  unfold Part.avg
  rw [sm.swap,sm.mul]

theorem Part.avg_right (X : Part n) (f : G n → Real) (z : Real) :
    X.avg (fun i => f i*z)=X.avg f*z := by
  unfold Part.avg;rw [sm.right,Semiring.mul_assoc]

def smooth (A X : Part n) (z : G n) := X.avg (fun x => A.mu (z+x))

variable [NeZero n]

theorem cross_eq (A B X Y : Part n) :
    cross A B X Y=B.size*whole (fun z => smooth A X z*smooth A Y z) := by
  have eq (x y : G n) : F A B (x-y)=B.size*whole (fun z => A.mu (z+x)*A.mu (z+y)) := by
    unfold F corr
    rw [← sm.shift x (fun i => A.mu i*A.mu (i-(x-y)))]
    apply congrArg (B.size*·)
    exact sm.eq (fun i _ => by rw [show i+x-(x-y)=i+y by grind only])
  simp only [cross,eq,whole,Part.avg_mul,Part.avg_sm,Part.avg_right,smooth]

theorem cauchy (A B X Y : Part n) :
    cross A B X Y * cross A B X Y ≤ energy A B X * energy A B Y := by
  have t := R.mulL (sm.cauchy (space n) (smooth A X) (smooth A Y)) (R.sq B.size)
  simp only [energy,cross_eq,whole]
  grind only

theorem max_energy (A B X Y : Part n) :
    cross A B X Y≤energy A B X ∨ cross A B X Y≤energy A B Y := by
  have h := cauchy A B X Y
  have px : 0≤energy A B X := cross_nonneg _ _ _ _
  apply Classical.byContradiction
  intro no
  have x : energy A B X<cross A B X Y := by grind only
  have y : energy A B Y<cross A B X Y := by grind only
  have u := R.strictR x (lt_of_le_of_lt px x)
  have v := R.mulL (le_of_lt y) px
  grind only

theorem start_energy {A B W : Part n} {L : Nat} (p : 1≤L)
    (size : B.xs.length ≤ 2^L*A.xs.length)
    (high : (5/4:Real)^High.exponent L ≤ moment A B W W (High.exponent L)) :
    ∃ X, Retains L (High.exponent L) W X ∧ 2 ≤ energy A B X^(4:Nat) := by
  have pv : 0<High.exponent L := by unfold High.exponent;omega
  obtain ⟨X,Y,hx,hy,gain⟩ := sift_mean pv size
    (le_trans (R.one_le_pow (by grind only) _) high)
  have big : 2≤cross A B X Y^(4:Nat) := by
    let v := High.exponent L
    have t : 2^(v+4) ≤ ((5/4:Real)^v)^(4:Nat) := by
      rw [← pow_mul,Nat.mul_comm v 4]
      have h : (2:Real)^(20:Nat)≤(5/4:Real)^(64:Nat) := by grind only
      have g := R.pow_le (R.pow0 (by grind only) _) h L
      rw [← pow_mul,← pow_mul] at g
      rw [show 4*v=64*L by unfold v High.exponent;omega]
      exact le_trans (R.pow_mono (by grind only) (by unfold v High.exponent;omega)) g
    have u := R.pow_le (R.pow0 (by grind only) _) (le_trans high gain) 4
    have s := le_trans t u
    rw [Semiring.pow_add,CommSemiring.mul_pow,← pow_mul,Nat.mul_comm (High.exponent L) 4,
      pow_mul] at s
    apply R.of_pow (R.pow0 (cross_nonneg _ _ _ _) _) pv
    apply R.cancelR (R.powP (by grind only : (0:Real)<2) 4)
    exact le_trans s (le_of_eq (CommRing.mul_comm _ _))
  rcases max_energy A B X Y with l|r
  · exact ⟨X,hx,le_trans big (R.pow_le (cross_nonneg _ _ _ _) l _)⟩
  · exact ⟨Y,hy,le_trans big (R.pow_le (cross_nonneg _ _ _ _) r _)⟩

#print axioms start_energy
end
end PathWeaverFormal.Roth
