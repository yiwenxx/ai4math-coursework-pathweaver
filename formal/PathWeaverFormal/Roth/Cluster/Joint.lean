import PathWeaverFormal.Roth.Restart.Rounds
import PathWeaverFormal.Roth.Cluster.Send

/-! Maximize a penalized energy over every permissible smoothed source. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Joint
open Roth.Record (last)
variable {n b j k l d e i : Nat} {r : Primitive n} {A B W V U X : Part n}
    {S : Source n}

def fine := 2^19
def floor (l : Nat) := 2^(19+l)

def Witness (r : Primitive n) (A B W V : Part n) (b l d i : Nat) :=
  ∃ (j : Nat) (S : Source n) (X : Part n), j≤b ∧ Price S B (ht j) ∧ Dominated r A B S ∧
    X ⊆ V ∧ Loss W X d ∧ dy (i+fine*j)≤energy S B X^orderK l

def score (r : Primitive n) (A B W V : Part n) (b l d : Nat) :=
  choose (last (Witness r A B W V b l d) (ht b*orderK l))

theorem top (r : Primitive n) (A B W V : Part n) (b l d : Nat) :
    score r A B W V b l d≤ht b*orderK l := (choose_spec (last _ _)).1

theorem realize (p : 0<score r A B W V b l d) :
    Witness r A B W V b l d (score r A B W V b l d) := (choose_spec (last _ _)).2.1 p

theorem submit (h : Witness r A B W V b l d i) : i≤score r A B W V b l d := by
  apply (choose_spec (last (Witness r A B W V b l d) (ht b*orderK l))).2.2 i _ h
  obtain ⟨j,T,Y,u,p,_,_,_,val⟩ := h
  have z : i+fine*j≤ht j*orderK l := by
    apply dy.le_iff.mp
    rw [dy.mul]
    exact le_trans val (R.pow_le (cross_nonneg _ _ _ _) (energy_cap p Y) _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) z)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ u)))

theorem cap (hj : j≤b) (p : Price S B (ht j)) (dom : Dominated r A B S)
    (sub : X ⊆ V) (loss : Loss W X d) (l : Nat) :
    energy S B X^orderK l<dy (score r A B W V b l d+fine*j+1) := by
  apply Classical.byContradiction
  intro no
  have bad := submit (b:=b) (l:=l) (V:=V) (d:=d) (r:=r) (W:=W) (A:=A) (B:=B)
    (i:=score r A B W V b l d+1) ⟨j,S,X,hj,p,dom,sub,loss,
      by rw [Nat.add_right_comm];grind only⟩
  omega

theorem inc (sub : V ⊆ U) (le : d≤e) : score r A B W V b l d≤score r A B W U b l e := by
  by_cases pos : 0<score r A B W V b l d
  · obtain ⟨j,T,Y,u,p,a,s,t,val⟩ := realize pos
    exact submit ⟨j,T,Y,u,p,a,Part.trans s sub,t.more le,val⟩
  · omega

theorem enough {M : Real} (h : 0≤M) (v : dy (floor l)≤M^orderK l) : 17/16≤M := by
  have lo : (17/16:Real)^8≤dy 1 := by rw [dy.one];grind only
  have x := R.pow_le (R.pow0 (by grind only : (0:Real)≤17/16) _) lo (floor l)
  rw [← pow_mul,← dy.mul,Nat.one_mul,show 8*floor l=orderK l by
    rw [floor,orderK,show 8=2^3 by decide,← Nat.pow_add];congr 1;omega] at x
  exact R.of_pow h (orderK_pos l) (le_trans x v)

theorem begin_score {M : Real} (hi : 9/8≤M) (room : b≤2^(l-2)) (l2 : 2≤l) :
    dy (floor l+fine*b)≤M^orderK l := by
  have lo : dy 5≤(9/8:Real)^32 := by unfold dy;grind only
  let t := 2^(17+l)
  have p := R.pow_le (dy.nn _) (le_trans lo
    (R.pow_le (by grind only : (0:Real)≤9/8) hi 32)) t
  rw [← dy.mul,← pow_mul,show 32*t=orderK l by
    rw [orderK,show 32=2^5 by decide];unfold t;rw [← Nat.pow_add];congr 1;omega] at p
  apply le_trans _ p
  apply dy.mono
  have v := Nat.mul_le_mul_left fine room
  rw [fine,← Nat.pow_add,show 19+(l-2)=17+l by omega] at v
  have f : floor l=4*t := by
    rw [floor,show 4=2^2 by decide];unfold t;rw [← Nat.pow_add];congr 1;omega
  rw [f,fine]
  unfold t;omega

theorem raise {M : Real} (p : 0≤M) (cost : dy ((b+1)*orderK l)≤M^orderK l)
    (hj : j≤b) : dy (floor 0+fine*j)≤M^orderK 0 := by
  have z := R.of_pow p (orderK_pos l) (le_trans (le_of_eq (dy.mul _ _).symm) cost)
  apply le_trans _ (R.pow_le (dy.nn _) z _)
  rw [← dy.mul]
  exact dy.mono (by unfold floor fine orderK;rw [Nat.succ_mul];omega)

theorem retain (l : Nat) : 1≤dy (2^18)*(1-17*eps l)^orderK l := by
  have z : 1≤2*(1-17*eps l)^(2^(4+l)) := by
    have := ep l;have := small l
    have c := cancel l
    rw [show 10+l=6+(4+l) by omega,dy.add,show dy 6=64 by unfold dy;grind only] at c
    have t := bernoulli_neg (by grind only : 0≤17*eps l) (by grind only) (2^(4+l))
    rw [dy.cast,show dy (4+l)*(17*eps l)=17*(dy (4+l)*eps l) by grind only] at t
    grind only
  have q := R.pow_le (by grind only : (0:Real)≤1) z (2^18)
  rw [one_pow,CommSemiring.mul_pow,← pow_mul,← Nat.pow_add,
    show 4+l+18=22+l by omega] at q
  exact q

theorem overtake {M N : Real} (hj : 0<j) (p : 0≤M)
    (h : dy (i+fine*j)≤M^orderK l) (next : (1-17*eps l)*M≤N) :
    dy (i+1+fine*(j-1))≤N^orderK l := by
  have nn : 0≤1-17*eps l := by have := small l;grind only
  apply le_trans _ (R.pow_le (R.mul0 nn p) next _)
  rw [CommSemiring.mul_pow]
  apply R.cancelL (dy.pos (2^18))
  rw [← dy.add,← Semiring.mul_assoc]
  apply le_trans _ (R.mulR (retain l) (R.pow0 p _))
  rw [Semiring.one_mul]
  apply le_trans _ h
  apply dy.mono
  unfold fine
  omega

end Joint
end
end PathWeaverFormal.Roth.Restart.Cluster
