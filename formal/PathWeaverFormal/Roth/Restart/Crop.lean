import PathWeaverFormal.Roth.Restart.Slice

/-! Executing a mesh certificate. Both output sets remain available for the next round. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n h k D d e v l u j s c z t : Nat} {A : Source n} {B W V U X Y H : Part n}
  {a M : Real}

def cut (j : Nat) := 31+2*j+1
def eps (j : Nat) := (dy (10+j))⁻¹

theorem ep (j : Nat) : 0<eps j := R.invP (dy.pos _)
theorem cancel (j : Nat) : dy (10+j)*eps j=1 :=
  Field.mul_inv_cancel (Ne.symm (ne_of_lt (dy.pos _)))
theorem small (j : Nat) : eps j≤1/1024 := by
  have g := R.mulR (dy.mono (show 10≤10+j by omega)) (le_of_lt (ep j))
  rw [cancel,show dy 10=1024 by unfold dy;grind only] at g
  grind only

structure Crop (A : Source n) (B W V U : Part n) (e j u : Nat) (M a : Real)
    (X Y : Part n) : Prop where
  px : X ⊆ V
  py : Y ⊆ V
  lx : Loss W X e
  ly : Loss W Y e
  ex : energy A B X ≤ 2*M
  ey : energy A B Y ≤ 2*M
  levels : Empirical.Layers X.xs U.xs Y.xs (fun x y => a*M≤F A B (x-y)) u
  hit : 2^(31+2*j) * Shell.total X.xs (fun x => cnt Y.xs (fun y => ¬ a*M≤F A B (x-y))) ≤
        X.xs.length*Y.xs.length

theorem cutoff (c : Nat) (pv : 0<v) (q : ∃ i, v=2^i) :
    ∃ a : Real, 0≤a ∧ a≤1 ∧ dy c*a^v=1 ∧ 1≤dy c*a := by
  obtain ⟨i,rfl⟩ := q
  obtain ⟨a,p,h⟩ := dy.root (le_of_lt (R.invP (dy.pos c))) i
  have e : dy c*a^(2^i:Nat)=1 := by
    rw [h,Field.mul_inv_cancel (Ne.symm (ne_of_lt (dy.pos _)))]
  have l : a≤1 := by
    apply R.of_pow (by grind only) pv
    rw [one_pow]
    apply R.cancelL (dy.pos c)
    rw [e,Semiring.mul_one]
    exact dy.one_le _
  refine ⟨a,p,l,e,?_⟩
  rw [← e]
  apply R.mulL _ (dy.nn _)
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pv)
  rw [hw,Semiring.pow_succ]
  have t := R.pow_le p l w
  rw [one_pow] at t
  exact le_trans (R.mulR t p) (le_of_eq (Semiring.one_mul _))

theorem crop [NeZero n] (p : Price A B h)
    (flat : Flat A B W V U h k D) (uw : U.xs.length ≤ 2*W.xs.length)
    (st : Slice (Record.value A B W V h k) h k (cut j) u v d e) (lim : e≤D) :
    ∃ M a X Y, 1≤M ∧ 0≤a ∧ dy (cut j)*a^v=1 ∧ 1≤dy (cut j)*a ∧
    dy (Record.value A B W V h k d)≤M^k ∧ Crop A B W V U e j u M a X Y := by
  obtain ⟨C,sub,cost,r⟩ := Record.realize st.start
  let M := energy A B C
  have pm : 0≤M := cross_nonneg _ _ _ _
  have pk : 0<k := by
    obtain ⟨t,pt,eq,_⟩ := st.factor
    rw [eq];exact Nat.mul_pos st.pos pt
  have high : 1≤M := by
    apply R.of_pow pm pk
    rw [one_pow]
    exact le_trans (dy.one_le _) r
  obtain ⟨a,pa,_,eq,aa⟩ := cutoff (cut j) st.pos st.pow
  have mom : M^v≤moment A B C C v := Tests.power _ _ _ _ st.pos
  have t : dy (cut j)*(a*M)^v≤moment A B C C v := by
    rw [CommSemiring.mul_pow,← Semiring.mul_assoc,eq,Semiring.one_mul]
    exact mom
  obtain ⟨X,Y,⟨sx,hx⟩,⟨sy,hy⟩,hit⟩ := sift_frequent (l := 31+2*j) st.pos p
    (le_trans (R.one_le_pow high _) mom) t
  have ax := Part.trans sx sub
  have ay := Part.trans sy sub
  have lx : Loss W X (d+(h*v+2)) := Loss.trans cost hx
  have ly : Loss W Y (d+(h*v+2)) := Loss.trans cost hy
  have room : d+(h*v+2)≤e := by have := st.room;omega
  have up (Z : Part n) (zs : Z ⊆ V) (zl : Loss W Z e) : energy A B Z≤2*M := by
    rw [← dy.one]
    apply Record.jump (u := 1) pk p r zs zl
    rw [Nat.mul_one];exact st.forward
  exact ⟨M,a,X,Y,high,pa,eq,aa,r,ax,ay,lx.more room,ly.more room,
    up X ax (lx.more room),up Y ay (ly.more room),layers p flat uw st lim lx ly ay pm r pa eq,hit⟩

end
end PathWeaverFormal.Roth.Restart
