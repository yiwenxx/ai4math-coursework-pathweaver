import PathWeaverFormal.Roth.Refine.Curve

/-! The fine mesh needs extra room for the union bound on earlier samples. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b j k l d v e i D W p t q : Nat} {Z : Nat → Nat}

def reserved (l : Nat) := if l=0 then least 0 else 2^(18+l)
def checkpoint (b : Nat) := 2^(84+128*b)
def baseWidth (b : Nat) := 2^(44+64*b)

theorem reserve_least (l : Nat) : least l ≤ reserved l := by
  unfold reserved
  split
  · subst l;exact Nat.le_refl _
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem reserve_pos (l : Nat) : 0<reserved l :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (reserve_least l)

theorem wide (inc : ∀ i j, i≤j → Z i≤Z j)
    (start : Joint.floor 0≤Z (checkpoint b)) (top : Z (lastBudget b)≤ht b*orderK 0) :
    ∃ d v, reserved 0 ≤ v ∧ Bend Z (Joint.floor 0) (lastBudget b) (spaceFor 0 b*v) d := by
  have u : Joint.floor 0+Z (lastBudget b) ≤ 2^(23+64*b) := by
    rw [ht,orderK,Nat.add_zero,← Nat.pow_add] at top
    have f : Joint.floor 0≤2^(64*b+22) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 23+64*b=64*b+22+1 by omega,Nat.pow_succ]
    omega
  apply curve (R:=2^(92+128*b)) (C:=baseWidth b) inc (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) (reserve_pos _) _ _ start
  · rw [show 8=2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 256=2^8 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [baseWidth,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro i _
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_right
    change 8*spaceFor 0 b*least 0≤_
    simp only [spaceFor,least,show 8=2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 256=2^8 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 256=2^8 by decide,checkpoint,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem narrow_at (hl : l≤2*b) (pl : 0<l) (inc : ∀ i j, i≤j → Z i≤Z j)
    (start : Joint.floor l≤Z (first b)) (top : Z (checkpoint b)≤2^(19+2*l)) :
    ∃ d v, reserved l ≤ v ∧ Bend Z (Joint.floor l) (checkpoint b) (spaceFor l b*v) d := by
  have u : Joint.floor l+Z (checkpoint b) ≤ 2^(20+2*l) := by
    have f : Joint.floor l≤2^(19+2*l) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 20+2*l=19+2*l+1 by omega,Nat.pow_succ]
    omega
  apply curve (R:=2^(78+128*b)) (C:=baseWidth b) inc (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) (reserve_pos _) _ _ start
  · rw [show 8=2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 256=2^8 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [baseWidth,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro i small
    have a := Nat.le_trans (Nat.add_le_add_left small _) u
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul a a))
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    simp only [reserved,show ¬l=0 by omega, ↓reduceIte]
    simp only [show 8=2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 256=2^8 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 256=2^8 by decide,first,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem narrow (hl : l≤b) (pl : 0<l) (inc : ∀ i j, i≤j → Z i≤Z j)
    (start : Joint.floor l≤Z (first b)) (top : Z (checkpoint b)≤2^(19+2*l)) :
    ∃ d v, reserved l ≤ v ∧ Bend Z (Joint.floor l) (checkpoint b) (spaceFor l b*v) d :=
  narrow_at (by omega) pl inc start top

theorem resize (h : Bend Z (Joint.floor l) D (spaceFor l b*v) d)
    (hv : reserved l≤v) (le : j≤b) :
    ∃ w, reserved l≤w ∧ Bend Z (Joint.floor l) D (spaceFor l j*w) d := by
  let z := 2^(64*(b-j))
  have a : z*spaceFor l j=spaceFor l b := by
    unfold z spaceFor
    rw [← Nat.pow_add];congr 1;omega
  refine ⟨v*z,Nat.le_trans hv (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)),?_⟩
  rwa [Nat.mul_comm v,Nat.mul_left_comm,← Nat.mul_assoc z,a]

variable {r : Primitive n} {A B H U V : Part n}

theorem shrink {M : Real} {x y t : Nat} (p : 0≤M) (h : dy x≤M^orderK l)
    (hi : M^orderK t<dy y) (ht : t=0) : x≤y*2^l := by
  have z := R.pow_le (R.pow0 p _) (le_of_lt hi) (2^l)
  rw [← pow_mul,← dy.mul,show orderK t*2^l=orderK l by
    rw [ht,orderK,orderK,← Nat.pow_add]] at z
  exact dy.le_iff.mp (le_trans h z)

theorem small_top (s : Joint.score r A B H V b 0 D<Joint.floor 0)
    (u : b<2^l) : Joint.score r A B H V b l D≤2^(19+2*l) := by
  let F := Joint.score r A B H V b
  by_cases z : 0<F l D
  · obtain ⟨j,S,X,hj,p,dom,sx,lx,v⟩ := Joint.realize z
    have compare (t : Nat) (ht : t=0) : F l D+Joint.fine*j≤(F 0 D+Joint.fine*j+1)*2^l := by
      have a := shrink (cross_nonneg _ _ _ _) v (Joint.cap hj p dom sx lx t) ht
      change F l D+Joint.fine*j≤(F t D+Joint.fine*j+1)*2^l at a
      rwa [ht] at a
    have a := compare 0 rfl
    have g : F 0 D + Joint.fine*j + 1≤Joint.fine*2^l := by
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ (show j+1≤2^l by omega))
      rw [Nat.mul_succ]
      change F 0 D<Joint.fine at s
      omega
    have q := Nat.mul_le_mul_right (2^l) g
    rw [Joint.fine,← Nat.pow_add,← Nat.pow_add,show 19+l+l=19+2*l by omega] at q
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) a) q
  · exact Nat.le_trans (Nat.le_of_not_gt z) (Nat.zero_le _)

theorem stage (hb : 8≤b)
    (init : ∃ X, X ⊆ V ∧ Loss H X (first b) ∧ 9/8≤energy (.start A) B X)
    (cost : Price (.start A) B (ht b))
    (all : ∀ l, l≤fineMesh b → Joint.Equal r A B H V U b l) :
    ∃ l D d v, l≤fineMesh b ∧ (l=0 ∨ l=fineMesh b) ∧ D≤lastBudget b ∧
      Joint.Equal r A B H V U b l ∧ reserved l≤v ∧
      Bend (Joint.score r A B H V b l) (Joint.floor l) D (spaceFor l b*v) d := by
  let F := Joint.score r A B H V b
  have up (l i j : Nat) (h : i≤j) : F l i≤F l j := Joint.inc (Part.self V) h
  by_cases lo : Joint.floor 0≤F 0 (checkpoint b)
  · obtain ⟨d,v,h,w⟩ := wide (up 0) lo (Joint.top _ _ _ _ _ _ _ _)
    exact ⟨0,_,d,v,Nat.zero_le _,Or.inl rfl,Nat.le_refl _,all _ (Nat.zero_le _),h,w⟩
  have start : Joint.floor (fineMesh b)≤F (fineMesh b) (first b) := by
    obtain ⟨X,s,t,h⟩ := init
    have q : b≤2^(fineMesh b-2) := by
      rw [fineMesh,Nat.add_sub_cancel_left];exact Nat.le_of_lt (Cluster.enough b)
    exact Joint.submit ⟨b,.start A,X,Nat.le_refl _,cost,fun k => le_of_eq (Restart.start r A B k),s,t,
      Joint.begin_score h q (by unfold fineMesh;omega)⟩
  have cap := small_top (Nat.lt_of_not_ge lo) (Nat.lt_of_lt_of_le (Cluster.enough b)
    (Nat.pow_le_pow_right (by decide) (show digits b≤fineMesh b by unfold fineMesh;omega)))
  obtain ⟨d,v,h,w⟩ := narrow (mesh_le hb) (by unfold fineMesh;omega) (up _) start cap
  exact ⟨_,_,d,v,Nat.le_refl _,Or.inr rfl,Nat.pow_le_pow_right (by decide) (by omega),
    all _ (Nat.le_refl _),h,w⟩

end
end PathWeaverFormal.Roth.Restart.Refine
