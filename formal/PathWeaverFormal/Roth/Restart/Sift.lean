import PathWeaverFormal.Roth.Restart.Panel

/-! Power-mean and frequency outputs with adjustable accuracy for integer weights. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables Sift
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n L v l : Nat} {A : Source n} {B X Y : Part n} {M : Real}
open Incidence (pairs)

namespace Tests
variable [NeZero n]
def tally (A : Source n) (X Y : Part n) (v : Nat) :=
  Sift.moment X.xs Y.xs (score A) v

def panel (A : Source n) (B : Part n) : Panel n (Trial n) where
  pool := pool A
  left := left A
  right := right A
  a := a A
  b := b A B
  ap := ap A
  bp := bp A B
  lhs := lhs A
  rhs := rhs A
  value := F A B
  c := multiplier A B
  cp := mp A B
  norm := by
    unfold a b multiplier Part.size
    simp only [Semiring.natCast_mul]
    have := sw A
    grind only
  joint_value := formula A B

theorem scaled (A : Source n) (B X Y : Part n) (v : Nat) :
    (X.size*Y.size)*moment A B X Y v =
      multiplier A B^v * (tally A X Y v:Real) :=
  (panel A B).scaled X Y v

theorem first (A : Source n) (B X Y : Part n) :
    (X.size*Y.size)*cross A B X Y =
      multiplier A B * (Shell.total (pairs X Y) (score A):Real) :=
  (panel A B).first X Y

theorem power (A : Source n) (B X Y : Part n) (hv : 0<v) :
    cross A B X Y ^ v ≤ moment A B X Y v :=
  (panel A B).power X Y hv

theorem scheme (hv : 0<v) (h : 1≤moment A B X Y v) :
    Scheme X.xs Y.xs (pool A) (left A) (right A) (a A) (b A B) v :=
  (panel A B).scheme hv h

theorem ordinary {X' Y' : Part n}
    (num : tally A X Y v*(pairs X' Y').length^v ≤
      2*(pairs X Y).length*(Shell.total (pairs X' Y') (score A))^v) (B : Part n) :
    moment A B X Y v ≤ 2*cross A B X' Y'^v :=
  (panel A B).ordinary num

theorem rare {p : G n × G n}
    (h : (2:Real)^(l+1)*F A B (p.1-p.2)^v ≤ moment A B X Y v) :
    lowAt l X.xs Y.xs (score A) v p := by
  unfold lowAt
  rw [grid_length]
  apply R.nat_le.mp
  simp only [Semiring.natCast_mul,R.cast_pow]
  change X.size*Y.size*((2:Real)^(l+1)*(score A p:Real)^v)≤(tally A X Y v:Real)
  have a := R.mulL h (R.mul0 X.s0 Y.s0)
  rw [scaled,formula,CommSemiring.mul_pow] at a
  apply R.cancelL (R.powP (mp A B) v)
  apply le_trans _ a
  exact le_of_eq (by grind only)

end Tests
open Tests
variable [NeZero n]

theorem sift_mean (hv : 0<v) (size : Price A B L)
    (big : 1≤moment A B X Y v) :
    ∃ X' Y' : Part n, Retains L v X X' ∧ Retains L v Y Y' ∧
      moment A B X Y v ≤ 2*cross A B X' Y'^v :=
  (panel A B).sift_mean hv (Tests.cost size) big

theorem sift_frequent (hv : 0<v) (size : Price A B L)
    (big : 1≤moment A B X Y v) (threshold : (2:Real)^(l+1)*M^v ≤ moment A B X Y v) :
    ∃ X' Y' : Part n, Retains L v X X' ∧ Retains L v Y Y' ∧
      2^l * Shell.total X'.xs (fun x => cnt Y'.xs (fun y => ¬ M≤F A B (x-y))) ≤
        X'.xs.length*Y'.xs.length := by
  obtain ⟨s,_,ok,le⟩ := Sift.frequentAt l (scheme hv big)
  obtain ⟨a,b,ha,hb,e⟩ := (panel A B).keep_rows (Tests.cost size) ok
  change rects X.xs Y.xs (left A) (right A) s = pairs a b at e
  rw [e,show (pairs a b).length=a.xs.length*b.xs.length from grid_length _ _] at le
  refine ⟨a,b,ha,hb,?_⟩
  rw [← count_grid a.xs b.xs (fun x y => ¬ M≤F A B (x-y))]
  apply Nat.le_trans _ le
  apply Nat.mul_le_mul_left
  apply cnt_mono
  intro p _ miss
  apply Tests.rare (B := B)
  apply le_trans _ threshold
  have up : F A B (p.1-p.2) ≤ M := by grind only
  exact R.mulL (R.pow_le (F_nonneg _ _ _) up _) (R.pow0 (by grind only) _)

end
end PathWeaverFormal.Roth.Restart
