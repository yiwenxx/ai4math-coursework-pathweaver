import PathWeaverFormal.Roth.Harmonics.Penalty

/-! Keep the old interval of losses, refining the precision within that interval. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b j v l : Nat} {r : Primitive n} {A B H U V : Part n}

theorem stage (hb : 8≤b)
    (init : ∃ X, X ⊆ V ∧ Loss H X (first b) ∧ 9/8≤energy (.start A) B X)
    (cost : Price (.start A) B (ht b))
    (all : ∀ l, l≤fineMesh b → Score.Equal r A B H V U b l) :
    ∃ l D d v, l≤fineMesh b ∧ (l=0 ∨ l=fineMesh b) ∧ D≤lastBudget b ∧
      Score.Equal r A B H V U b l ∧ reserved (2*l)≤v ∧
      Bend (Score.score r A B H V b l) (Joint.floor (2*l)) D (spaceFor (2*l) b*v) d := by
  let F := Score.score r A B H V b
  have up (l i j : Nat) (h : i≤j) : F l i≤F l j := Score.inc (Part.self V) h
  by_cases lo : Joint.floor 0≤F 0 (checkpoint b)
  · obtain ⟨d,v,h,w⟩ := wide (up 0) lo (by simpa only [Nat.mul_zero] using (Score.top r A B H V b 0 (lastBudget b)))
    exact ⟨0,_,d,v,Nat.zero_le _,Or.inl rfl,Nat.le_refl _,all _ (Nat.zero_le _),h,w⟩
  have start : Joint.floor (2*fineMesh b)≤F (fineMesh b) (first b) := by
    obtain ⟨X,s,t,h⟩ := init
    have q : b≤2^(fineMesh b-2) := by
      rw [fineMesh,Nat.add_sub_cancel_left];exact Nat.le_of_lt (Cluster.enough b)
    exact Score.submit ⟨b,.start A,X,Nat.le_refl _,cost,fun k => le_of_eq (Restart.start r A B k),s,t,
      Score.enter h q (by unfold fineMesh;omega)⟩
  have cap := Score.small_top (Nat.lt_of_not_ge lo) (Nat.lt_of_lt_of_le (Cluster.enough b)
    (Nat.pow_le_pow_right (by decide) (show digits b≤fineMesh b by unfold fineMesh;omega)))
  obtain ⟨d,v,h,w⟩ := narrow_at (Nat.mul_le_mul_left 2 (mesh_le hb)) (by unfold fineMesh;omega) (up _) start cap
  exact ⟨_,_,d,v,Nat.le_refl _,Or.inr rfl,Nat.pow_le_pow_right (by decide) (by omega),
    all _ (Nat.le_refl _),h,w⟩

theorem sample_room (hl : l=0 ∨ l=fineMesh b) (hj : j≤b) (hv : reserved (2*l)≤v) :
    accuracy (2*l) j+3≤v := by
  apply Nat.le_trans _ hv
  unfold accuracy reserved
  split
  · decide
  · have t := Cluster.enough b
    have s := Nat.lt_two_pow_self (n:=2*l)
    have e : l=2+digits b := by unfold fineMesh at hl;omega
    have g := Nat.pow_le_pow_right (by decide : 0<2) (show digits b≤2*l by omega)
    rw [Nat.pow_add]
    omega

theorem final_gain {M w : Real} (p : 17/16≤M) (t : (1-18*eps l)*M≤w) :
    133/128≤w := by
  have := small l
  have h := R.mulR (by grind only : 1-18*(1/1024)≤1-18*eps l)
    (by grind only : 0≤M)
  grind only

end
end PathWeaverFormal.Roth.Restart.Harmonics
