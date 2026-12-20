import PathWeaverFormal.Roth.Harmonics.Transfer

/-! Separate the precision of the high moment from the precision of the restart. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Score
open Roth.Record (last)
variable {n b j k l d e i : Nat} {r : Primitive n} {A B W V U X : Part n}
    {S : Source n}


def Witness (r : Primitive n) (A B W V : Part n) (b l d i : Nat) :=
  ∃ (j : Nat) (S : Source n) (X : Part n), j≤b ∧ Price S B (ht j) ∧ Dominated r A B S ∧
    X ⊆ V ∧ Loss W X d ∧ dy (i+Joint.floor l*j)≤energy S B X^orderK (2*l)

def score (r : Primitive n) (A B W V : Part n) (b l d : Nat) :=
  Classical.choose (last (Witness r A B W V b l d) (ht b*orderK (2*l)))

theorem top (r : Primitive n) (A B W V : Part n) (b l d : Nat) :
    score r A B W V b l d≤ht b*orderK (2*l) := (choose_spec (last _ _)).1

theorem realize (p : 0<score r A B W V b l d) :
    Witness r A B W V b l d (score r A B W V b l d) := (choose_spec (last _ _)).2.1 p

theorem submit (h : Witness r A B W V b l d i) : i≤score r A B W V b l d := by
  apply (choose_spec (last (Witness r A B W V b l d) (ht b*orderK (2*l)))).2.2 i _ h
  obtain ⟨j,T,Y,u,p,_,_,_,val⟩ := h
  have z : i+Joint.floor l*j≤ht j*orderK (2*l) := by
    apply dy.le_iff.mp
    rw [dy.mul]
    exact le_trans val (R.pow_le (cross_nonneg _ _ _ _) (energy_cap p Y) _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) z)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ u)))

theorem cap (hj : j≤b) (p : Price S B (ht j)) (dom : Dominated r A B S)
    (sub : X ⊆ V) (loss : Loss W X d) (l : Nat) :
    energy S B X^orderK (2*l)<dy (score r A B W V b l d+Joint.floor l*j+1) := by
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

section
variable {n b e l : Nat} [NeZero n] {r : Primitive n} {Γ : List (G n)}
    {A B W V U : Part n}
def Equal (r : Primitive n) (A B W V U : Part n) (b l : Nat) :=
  ∀ d, d≤lastBudget b → score r A B W U b l d=score r A B W V b l d

omit [NeZero n] in
theorem time (hb : 8≤b) :
    (lastBudget b+1)*(fineMesh b+1)*(ht b*orderK (2*fineMesh b))<base b^20 := by
  have H : lastBudget b+1≤2^(97+128*b) := by
    rw [lastBudget,show 97+128*b=96+128*b+1 by omega,Nat.pow_succ]
    have := Nat.two_pow_pos (96+128*b)
    omega
  have m := Cluster.mesh_le hb
  have p : fineMesh b+1≤2^b := Nat.le_trans (by omega) Nat.lt_two_pow_self
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul H p))
  simp only [base,ht,orderK,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

omit [NeZero n] in
theorem plateau (r : Primitive n) (A B W : Part n) (C : Nat → Part n)
    (sub : ∀ i, C i ⊆ C (i+1)) (hb : 8≤b) :
    ∃ i, i<base b^20 ∧ ∀ l, l≤fineMesh b → Equal r A B W (C i) (C (i+1)) b l := by
  let m := fineMesh b+1
  let F i d := score r A B W (C i) b (d%m) (d/m)
  have pos : 0<m := Nat.succ_pos _
  have cap (i d : Nat) : F i d≤ht b*orderK (2*fineMesh b) :=
    Nat.le_trans (top _ _ _ _ _ _ _ _) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by have u : d%m<fineMesh b+1 := Nat.mod_lt _ pos;omega)))
  obtain ⟨i,hi,eq⟩ := simultaneous F (fun i _ _ _ => inc (sub i) (Nat.le_refl _))
    (cap _) (time hb)
  refine ⟨i,hi,fun l h d hd => ?_⟩
  have hl : l<m := Nat.lt_succ_of_le h
  have p : l+d*m<(lastBudget b+1)*m := by
    have := Nat.mul_le_mul_right m hd
    rw [Nat.succ_mul];omega
  have x := eq _ p
  unfold F at x
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hl,
    Nat.mod_eq_of_lt hl,Nat.zero_add] at x
  exact x

theorem spatial (W : r.Reg Γ (4*b) e) (T : r.Reg Γ (4*b) (e+3*step (4*b)))
    (A B : Part n) (hb : 8≤b) :
    ∃ i, (∀ l, l≤fineMesh b → Equal r A B W.B (W.chain i) (W.chain (i+1)) b l) ∧
      (W.chain (i+1)).xs.length≤2*W.B.xs.length ∧
      (∀ y ∈ W.chain i, ∀ a ∈ T.B, y+a ∈ W.chain (i+1)) ∧
      (∀ x ∈ W.chain i, ∀ a ∈ T.B, ∀ t ∈ T.B, x+(a-t) ∈ W.chain (i+1)) := by
  obtain ⟨i,hi,f⟩ := plateau r A B W.B W.chain W.next hb
  have size := Nat.le_trans (Part.length_le
    (Part.trans (chain_small W hb hi) W.ie)) W.twice
  have plus (y) (hy : y ∈ W.chain i) (a) (ha : a ∈ T.B) : y+a ∈ W.chain (i+1) :=
    W.move i y hy (fun k hk => le_trans (T.inside ha k hk) (rad.mono (by omega)))
  have diff (x) (hx : x ∈ W.chain i) (a) (ha : a ∈ T.B) (t) (ht : t ∈ T.B) :
      x+(a-t) ∈ W.chain (i+1) := by
    apply W.move i x hx
    intro k hk
    have := T.inside ha k hk
    have := T.inside ht k hk
    have := r.gap_sub k a t
    have := (scale hb).sb
    have := rad.twice (show e+2*step (4*b)+1≤e+3*step (4*b) by omega)
    grind only
  exact ⟨i,f,size,plus,diff⟩

end
end Score
end
end PathWeaverFormal.Roth.Restart.Harmonics
