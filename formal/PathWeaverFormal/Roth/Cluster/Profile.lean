import PathWeaverFormal.Roth.Cluster.Shifts
import PathWeaverFormal.Roth.Restart.Target

/-! A large subset with high profile, and the precision needed for transmission. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n h j d K : Nat} {S : Source n} {B U W X Y : Part n} {a M : Real}
def fee (h j : Nat) := (10+(14+j))+h

theorem keep_high [NeZero n] (price : Price S B h) (j : Nat) (big : 1≤energy S B X) :
    ∃ Y, Y ⊆ X ∧ Loss X Y (fee h j) ∧ close S B X Y ((1-2*delta j)*energy S B X) := by
  let M := energy S B X
  let P (x : G n) := (1-delta j)*M≤profile S B X x
  have p := delta_pos j
  have le (x) (_ : x∈X.xs) : profile S B X x ≤ (1-delta j)*M+
      (@ite Real (P x) (propDecidable _) 1 0)*dy h := by
    by_cases q : P x
    · rw [ite_eq_left q,Semiring.one_mul]
      have a : profile S B X x≤dy h := Part.avg_hi (fun _ _ => F_le price _)
      have := R.mul0 (by have := delta_small j;have := small j;grind only :
        0≤1-delta j) (by unfold M;grind only : 0≤M)
      grind only
    · rw [ite_eq_right q,Semiring.zero_mul];unfold P at q;grind only
  have t := sm.le le
  rw [sm.add,sm.const,sm.right,sm.indicator,← Part.mean] at t
  change X.size*M ≤ X.size*((1-delta j)*M)+(cnt X.xs P:Real)*dy h at t
  have r : X.size*delta j≤(cnt X.xs P:Real)*dy h := by
    have := R.mulL big (R.mul0 X.s0 (le_of_lt p))
    unfold M at *
    grind only
  have size : X.xs.length≤2^(fee h j)*cnt X.xs P := by
    apply dy.lower
    have u := R.mulL r (dy.nn (10+(14+j)))
    rw [delta,CommSemiring.mul_left_comm,cancel,Semiring.mul_one] at u
    rw [fee,dy.add];change X.size≤_
    grind only
  have pos := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le X.pos size)
  refine ⟨X.keep P pos,fun _ m => (Part.kept.mp m).1,size,?_⟩
  intro y hy
  have t := (Part.kept.mp hy).2
  unfold P M at t;grind only

theorem kept {t : Real} (base : 17/16≤t) (ready : (1-eps j)*t≤M) :
    1≤(1-2*delta j)*M ∧ (1-2*delta j)*M≤M := by
  have := delta_small j
  have := small j
  have := R.mulL base (by grind only : 0≤1-eps j)
  have q : 21/20≤M := by grind only
  have := R.mulL q (by grind only : 0≤1-2*delta j)
  have := R.mul0 (le_of_lt (delta_pos j)) (by grind only : 0≤M)
  grind only

theorem lowered (p : 0≤M) (hc : a^orderK j≤2*M^orderK j) :
    a^orderK j≤4*((1-2*delta j)*M)^orderK j := by
  have t := R.mulR (near_unit j) (R.pow0 p (orderK j))
  rw [CommSemiring.mul_pow]
  grind only

theorem delta_gap (j : Nat) : 4*delta j≤eps j := by
  apply R.cancelL (dy.pos (10+j))
  rw [cancel]
  have t := R.mulR (dy.mono (show 2+(10+j)≤10+(14+j) by omega)) (le_of_lt (delta_pos j))
  rw [dy.add 2,show dy 2=4 by unfold dy;grind only] at t
  have l := le_trans t (le_of_eq (cancel (14+j)))
  unfold delta at *
  grind only

theorem premium (j : Nat) (p : 0≤M) : M≤(1+eps j)*((1-2*delta j)*M) := by
  have a := R.mulR (delta_gap j) p
  have b := R.mulR (small j) (R.mul0 (le_of_lt (delta_pos j)) p)
  have c := R.mul0 (le_of_lt (delta_pos j)) p
  grind only

theorem bar_pos (j : Nat) : 0<bar j := by have := small j;unfold bar;grind only

private theorem price_bar (j : Nat) : 1≤dy 4096*bar j^orderK j := by
  have s : 1≤2*bar j^(2^(10+j)) := by
    have := ep j;have := small j
    have t := bernoulli_neg (by grind only : 0≤1/4*eps j) (by grind only) (2^(10+j))
    rw [dy.cast] at t
    have := cancel j
    rw [show dy (10+j)*(1/4*eps j)=1/4*(dy (10+j)*eps j) by grind only,cancel] at t
    unfold bar;grind only
  have t := R.pow_le (by grind only : (0:Real)≤1) s 4096
  rw [one_pow,CommSemiring.mul_pow,← pow_mul] at t
  rw [show orderK j=2^(10+j)*4096 by
    rw [orderK,show 4096=2^12 by decide,← Nat.pow_add];congr 1;omega]
  exact t

theorem threshold (j : Nat) (p : 0≤M) :
    M^orderK j≤dy 8192*(bar j*((1-2*delta j)*M))^orderK j := by
  have h := R.mono (price_bar j) (near_unit j) (by grind only) (by
    have := near_unit j;grind only)
  rw [Semiring.one_mul,show ∀ u v : Real,dy 4096*u*(2*v)=dy 4096*2*(u*v) by intros;grind only,
    ← CommSemiring.mul_pow] at h
  have le : dy 4096*2≤dy 8192 := by
    rw [← dy.one,← dy.add];exact dy.mono (by decide)
  have u := R.pow0 (R.mul0 (le_of_lt (bar_pos j))
    (by have := delta_small j;have := small j;grind only : 0≤1-2*delta j)) (orderK j)
  have g := R.mulR (le_trans h (R.mulR le u)) (R.pow0 p (orderK j))
  rw [Semiring.one_mul,Semiring.mul_assoc,← CommSemiring.mul_pow,Semiring.mul_assoc] at g
  exact g

theorem success (j : Nat) (p : 0≤M) :
    (1-7*eps j)*M≤(1-3*eps j)*((1-2*eps j)*((1-2*delta j)*M)) := by
  have := small j
  have := delta_small j
  have := R.mul0 (le_of_lt (ep j)) (le_of_lt (delta_pos j))
  have b : 1-4*eps j≤(1-2*eps j)*(1-2*delta j) := by grind only
  have := R.mulL b (by grind only : 0≤1-3*eps j)
  have := R.sq (eps j)
  have := R.mulR (by grind only :
    1-7*eps j≤(1-3*eps j)*((1-2*eps j)*(1-2*delta j))) p
  grind only

end
end PathWeaverFormal.Roth.Restart.Cluster
