import PathWeaverFormal.Roth.Cluster.Deviation

/-! A majority vote controls misses independently of the number of samples. Heavy false positives are counted separately. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Shell Empirical ProjectionTails
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace All
variable {α : Type} {m v A : Nat}
def pass (P : α → α → Prop) (x : α) (w : Fin m → α) := (m+1)/2≤successes w (P x)
def light (ys : List α) (P : α → α → Prop) (bad : α → Prop) (v : Nat) (x : α) :=
  bad x ∧ 2^v*cnt ys (P x)≤ys.length
def heavy (ys : List α) (P : α → α → Prop) (bad : α → Prop) (v : Nat) (x : α) :=
  bad x ∧ ys.length<2^v*cnt ys (P x)
def good (ys rs : List α) (P : α → α → Prop) (bad : α → Prop) (v A : Nat) (w : Fin m → α) :=
  A*cnt ys (fun x => ¬pass P x w)≤ys.length ∧
  A*cnt rs (fun x => light ys P bad v x ∧ pass P x w)≤ys.length

theorem miss (ys : List α) (P : α → α → Prop) (py : 0<ys.length) (pm : 0<m)
    (low : 8*A≤2^(2*v))
    (hit : 2^(2*v)*total ys (fun x => cnt ys (fun y => ¬P x y))≤ys.length*ys.length) :
    4*A*total (samples ys m) (fun w => cnt ys (fun x => ¬pass P x w))≤
      ys.length*(samples ys m).length := by
  rw [count_swap _ _ (fun w x => ¬pass P x w)]
  let vs := samples ys m
  have b (x) : ys.length*m*cnt vs (fun w => ¬pass P x w) ≤
      2*(vs.length*m)*cnt ys (fun y => ¬P x y) := by
    let g (w : Fin m → α) := successes w (fun y => ¬P x y)
    have h := markov vs (fun w => ¬pass P x w) (fun w => 2*g w) (B:=m) (by
      intro w bad
      have z := cnt_neg (List.finRange m) (fun i => P x (w i))
      rw [List.length_finRange] at z
      unfold pass successes at bad
      unfold g successes
      dsimp only
      omega)
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [total_mul,Nat.mul_left_comm ys.length 2,show ys.length*total vs g=
      vs.length*(m*cnt ys (fun y => ¬P x y)) from sum_fails _ _ _]
    exact Nat.le_of_eq (by ac_rfl)
  have sub := total_mono ys b
  rw [total_mul,total_mul] at sub
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos py pm)
  rw [Nat.mul_left_comm (ys.length*m)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ sub)
  have g := Nat.mul_le_mul_right (vs.length*m) (Nat.le_trans (Nat.mul_le_mul_right _ low) hit)
  exact Nat.le_trans (Nat.le_of_eq (by grind only)) (Nat.le_trans g (Nat.le_of_eq (by unfold vs;ac_rfl)))

theorem half {v₂ : Nat} (ys rs : List α) (P : α → α → Prop) (bad : α → Prop)
    (py : 0<ys.length) (pm : 0<m)
    (low : 8*A≤2^(2*v))
    (bound : 4*A*total (samples ys m) (fun w => cnt rs (fun x => light ys P bad v₂ x ∧ pass P x w))≤
      ys.length*(samples ys m).length)
    (hit : 2^(2*v)*total ys (fun x => cnt ys (fun y => ¬P x y))≤ys.length*ys.length) :
    (samples ys m).length ≤ 2*cnt (samples ys m) (good ys rs P bad v₂ A) := by
  let vs := samples ys m
  let l (w : Fin m → α) := cnt ys (fun x => ¬pass P x w)
  let r (w : Fin m → α) := cnt rs (fun x => light ys P bad v₂ x ∧ pass P x w)
  let ok : (Fin m → α) → Prop := good ys rs P bad v₂ A
  have le := markov vs (fun w => ¬ok w) (fun w => A*(l w+r w)) (B:=ys.length) (by
    intro w h
    change ¬(A*l w≤ys.length ∧ A*r w≤ys.length) at h
    rw [Nat.mul_add];omega)
  rw [total_mul,total_add,Nat.mul_add] at le
  have a : 4*A*total vs l≤ys.length*vs.length := miss ys P py pm low hit
  have b : 4*A*total vs r≤ys.length*vs.length := bound
  rw [Nat.mul_assoc] at a b
  have k := congrArg (ys.length*·) (cnt_neg vs ok)
  rw [Nat.mul_add] at k
  apply Nat.le_of_mul_le_mul_left _ py
  rw [Nat.mul_left_comm]
  change ys.length*vs.length≤2*(ys.length*cnt vs ok)
  omega

theorem transfer (ys rs : List α) (P : α → α → Prop) (bad : α → Prop)
    (rare : A*cnt rs (heavy ys P bad v)≤ys.length)
    {f g : Fin m → α} (hf : good ys rs P bad v A f) (hg : good ys rs P bad v A g)
    (tr : α → α) (nd : ys.Nodup) (inj : Function.Injective tr)
    (sub : ∀ x ∈ ys, tr x ∈ rs)
    (eq : ∀ x ∈ ys, ∀ i, P x (f i) ↔ P (tr x) (g i)) :
    A*cnt ys (fun x => bad (tr x))≤3*ys.length := by
  let wrong x := light ys P bad v x ∧ pass P x g
  have l : A*cnt ys (fun x => wrong (tr x))≤ys.length := by
    apply Nat.le_trans _ hg.2
    exact Nat.mul_le_mul_left _ (cnt_inject nd tr inj (fun x hx u => ⟨sub x hx,u⟩))
  have r : A*cnt ys (fun x => heavy ys P bad v (tr x))≤ys.length := by
    apply Nat.le_trans _ rare
    exact Nat.mul_le_mul_left _ (cnt_inject nd tr inj (fun x hx u => ⟨sub x hx,u⟩))
  have z := hf.1
  apply Nat.le_trans (Nat.mul_le_mul_left _ (cnt_mono (Q:=fun x =>
    ¬pass P x f ∨ wrong (tr x) ∨ heavy ys P bad v (tr x)) ?_))
  · have c := cnt_or ys (fun x => ¬pass P x f) (fun x => wrong (tr x) ∨ heavy ys P bad v (tr x))
    have d := cnt_or ys (fun x => wrong (tr x)) (fun x => heavy ys P bad v (tr x))
    have h := Nat.mul_le_mul_left A (Nat.le_trans c (Nat.add_le_add_left d _))
    rw [Nat.mul_add,Nat.mul_add] at h
    omega
  intro x hx u
  by_cases t : pass P x f
  · by_cases e : 2^v*cnt ys (P (tr x))≤ys.length
    · refine Or.inr (Or.inl ⟨⟨u,e⟩,?_⟩)
      exact Nat.le_trans t (cnt_mono (fun i _ => (eq x hx i).mp))
    · exact Or.inr (Or.inr ⟨u,by omega⟩)
  · exact Or.inl t

end All
end
end PathWeaverFormal.Roth.Restart.Cluster
