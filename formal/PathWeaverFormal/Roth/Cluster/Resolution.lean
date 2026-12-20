import PathWeaverFormal.Roth.Cluster.Ramp

/-! All levels are stable on the same adjacent spatial domains. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Joint
variable {n b e l : Nat} [NeZero n] {r : Primitive n} {Γ : List (G n)}
    {A B W V U : Part n}
def Equal (r : Primitive n) (A B W V U : Part n) (b l : Nat) :=
  ∀ d, d≤lastBudget b → score r A B W U b l d=score r A B W V b l d

omit [NeZero n] in
theorem time (hb : 8≤b) :
    (lastBudget b+1)*(fineMesh b+1)*(ht b*orderK (fineMesh b))<base b^20 := by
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
  have cap (i d : Nat) : F i d≤ht b*orderK (fineMesh b) :=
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

omit [NeZero n] in
theorem descend {d : Nat} (z : 4*Ramp.target b≤score r A B W V b (l+1) d) :
    Ramp.target b≤score r A B W V b l d := by
  have pt : 0<Ramp.target b := Nat.two_pow_pos _
  obtain ⟨j,S,X,hj,p,dom,sx,lx,v⟩ := realize (by omega :
    0<score r A B W V b (l+1) d)
  have le : fine*j≤Ramp.target b := by
    have t : j≤2^fineMesh b := Nat.le_trans hj (Nat.le_trans (Nat.le_of_lt (Cluster.enough b))
      (Nat.pow_le_pow_right (by decide) (by unfold fineMesh;omega)))
    rw [Ramp.target,floor,Nat.pow_add]
    exact Nat.mul_le_mul_left _ t
  refine submit ⟨j,S,X,hj,p,dom,sx,lx,?_⟩
  apply R.of_pow (R.pow0 (cross_nonneg _ _ _ _) _) (by decide : 0<2)
  rw [← dy.mul,← pow_mul,show orderK l*2=orderK (l+1) from (Nat.pow_succ 2 _).symm]
  exact le_trans (dy.mono (by omega)) v

omit [NeZero n] in
theorem energy_floor {M : Real} {i : Nat} (p : 0≤M)
    (hi : 7*floor l≤8*i) (v : dy i≤M^orderK l) : 17/16≤M := by
  have lo : (17/16:Real)^10≤dy 1 := by rw [dy.one];grind only
  have x := R.pow_le (R.pow0 (by grind only : (0:Real)≤17/16) _) lo i
  rw [← pow_mul,← dy.mul,Nat.one_mul] at x
  have eq : orderK l=8*floor l := by
    rw [floor,orderK,show 8=2^3 by decide,← Nat.pow_add]
    congr 1;omega
  have left : 1≤(17/16:Real) := by grind only
  have lift : (17/16:Real)^orderK l≤(17/16)^ (10*i) := by
    have le : orderK l≤10*i := by omega
    obtain ⟨w,e⟩ := Nat.exists_eq_add_of_le le
    rw [show 10*i=orderK l+w from e,Semiring.pow_add]
    have t := R.pow_le (by grind only : (0:Real)≤1) left w
    rw [one_pow] at t
    simpa only [Semiring.mul_one] using R.mulL t (R.pow0 (by grind only : (0:Real)≤17/16) (orderK l))
  exact R.of_pow p (orderK_pos l) (le_trans lift (le_trans x v))

omit [NeZero n] in
theorem choose_stage (hb : 8≤b)
    (init : ∃ X, X ⊆ V ∧ Loss W X (first b) ∧ 9/8≤energy (.start A) B X)
    (cost : Price (.start A) B (ht b))
    (all : ∀ l, l≤fineMesh b → Equal r A B W V U b l) :
    ∃ l D d e v, l≤b ∧ D≤lastBudget b ∧ Equal r A B W V U b l ∧
      7*floor l≤8*score r A B W V b l d ∧
      Window (score r A B W V b l) 0 D (spaceFor l b) (least l) 8192 (widthCost b b) d e v := by
  let F := score r A B W V b
  have up (l i j : Nat) (h : i≤j) : F l i≤F l j := inc (Part.self V) h
  have start : Ramp.target b≤F (fineMesh b) (Ramp.checkpoint b (fineMesh b)) := by
    obtain ⟨X,s,t,h⟩ := init
    have q : b≤2^(fineMesh b-2) := by
      rw [fineMesh,Nat.add_sub_cancel_left];exact Nat.le_of_lt (Cluster.enough b)
    rw [Ramp.checkpoint,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact submit ⟨b,.start A,X,Nat.le_refl _,cost,fun k => le_of_eq (start r A B k),s,t,
      begin_score h q (by unfold fineMesh;omega)⟩
  suffices ∀ l, l≤fineMesh b → Ramp.target b≤F l (Ramp.checkpoint b l) →
      ∃ k D d e v, k≤fineMesh b ∧ D≤lastBudget b ∧ 7*floor k≤8*F k d ∧
        Window (F k) 0 D (spaceFor k b) (least k) 8192 (widthCost b b) d e v by
    obtain ⟨k,D,d,e,v,u,p,s,w⟩ := this _ (Nat.le_refl _) start
    exact ⟨k,D,d,e,v,Nat.le_trans u (mesh_le hb),p,all _ u,s,w⟩
  intro l
  induction l with
  | zero =>
    intro _ z
    obtain ⟨d,e,v,w⟩ := high_stage hb (up 0) (top _ _ _ _ _ _ _ _)
    have h := Nat.le_trans z (Nat.le_trans (up 0 _ _ (Ramp.at_most hb _)) w.start)
    have t : floor 0≤Ramp.target b := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨0,_,d,e,v,Nat.zero_le _,Nat.le_refl _,by omega,up 0 _ d (Nat.zero_le _),
      w.cap,w.high,w.wide,w.stable,w.slope⟩
  | succ l ih =>
    intro f z
    by_cases small : F (l+1) (Ramp.checkpoint b l)<4*Ramp.target b
    · obtain ⟨d,e,v,y,w⟩ := Ramp.ramp hb f (up _) z small
      have t : floor (l+1)≤Ramp.target b := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨l+1,_,d,e,v,f,Nat.le_trans (Ramp.at_most hb l)
        (Nat.pow_le_pow_right (by decide) (by omega)),by omega,w⟩
    exact ih (by omega) (descend (Nat.le_of_not_gt small))

end Joint
end
end PathWeaverFormal.Roth.Restart.Cluster
