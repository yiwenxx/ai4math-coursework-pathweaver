import PathWeaverFormal.ShellTables
import PathWeaverFormal.Roth.Cluster.Samples

/-! Summing the exceptional rows over geometric probability bands. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Shell Empirical ProjectionTails
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {α : Type} {u m v A : Nat}

def Layers (ys rs : List α) (P : α → α → Prop) (u v : Nat) :=
  ∀ t, 0<t → cnt rs (fun x => ys.length≤2^(t*v)*cnt ys (P x))≤2^(t*(v*u))*ys.length

namespace All
variable (ys rs : List α) (P : α → α → Prop) (bad : α → Prop)

theorem band (t : Nat) (ok : α → Prop) (le : ∀ x, ok x → light ys P bad (t*v) x)
    (few : cnt rs ok≤2^((t+1)*(v*u))*ys.length)
    (large : 16*u≤m) (hv : 4≤v) (pt : 0<t) (pos : 0<v*u) :
    2^(t*(v*u)+1)*total (samples ys m) (fun w => cnt rs (fun x => ok x ∧ pass P x w))≤
      ys.length*(samples ys m).length := by
  have h (x) (hx : ok x) :
      2^(4*(t*(v*u)))*cnt (samples ys m) (pass P x)≤(samples ys m).length := by
    have z := ShellTables.rare_rows ys (m:=m) (fun _ => P x) (fun _ => (le x hx).2) ((m+1)/2)
    rw [← Nat.pow_mul,Nat.mul_pow] at z
    rw [length_samples]
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
    rw [← Nat.mul_assoc,← Nat.pow_add]
    apply Nat.le_trans _ z
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    have x := Nat.mul_le_mul_left (t*v) large
    have y := Nat.mul_le_mul_right m (show 4≤t*v from
      Nat.le_trans hv (Nat.le_mul_of_pos_left _ pt))
    have w := Nat.mul_le_mul_left (t*v) (show m≤2*((m+1)/2) by omega)
    rw [show t*v*(16*u)=16*(t*(v*u)) by grind only] at x
    rw [Nat.mul_left_comm] at w
    omega
  have g := scale_count rs (samples ys m) ok (pass P) _ _ h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (4*(t*(v*u))))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans g (Nat.mul_le_mul_right _ few)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.mul_assoc (2^(4*(t*(v*u))))]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_mul_of_pos_left (v*u) pt
  rw [Nat.succ_mul];omega

theorem tail (layers : Layers ys rs P u v) (large : 16*u≤m) (hv : 4≤v) (pos : 0<v*u)
    (n t : Nat) (pt : 0<t) (cap : rs.length≤2^((t+n)*(v*u))*ys.length) :
    2^(t*(v*u))*total (samples ys m) (fun w => cnt rs
      (fun x => light ys P bad (t*v) x ∧ pass P x w)) ≤ ys.length*(samples ys m).length := by
  induction n generalizing t with
  | zero =>
    have s := band ys rs P bad t (light ys P bad (t*v)) (fun _ h => h)
      (u:=u) (v:=v) (Nat.le_trans (cnt_le ..) (Nat.le_trans cap
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega)))))) large hv pt pos
    rw [Nat.pow_succ',Nat.mul_assoc] at s;omega
  | succ n ih =>
    let ok (x) := light ys P bad (t*v) x ∧ ys.length≤2^((t+1)*v)*cnt ys (P x)
    have few : cnt rs ok≤2^((t+1)*(v*u))*ys.length :=
      Nat.le_trans (cnt_mono (fun _ _ h => h.2)) (layers _ (by omega))
    have a := band ys rs P bad t ok (fun _ h => h.1) few large hv pt pos
    have c := ih (t+1) (by omega) (by rw [show t+1+n=t+n.succ by omega];exact cap)
    have b := Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<2)
        (show t*(v*u)+1≤(t+1)*(v*u) by rw [Nat.succ_mul];omega))) c
    let T x (w : Fin m → α) := light ys P bad (t*v) x ∧ pass P x w
    let B x (w : Fin m → α) := ok x ∧ pass P x w
    let C x (w : Fin m → α) := light ys P bad ((t+1)*v) x ∧ pass P x w
    have sg (w) : cnt rs (fun x => T x w)≤cnt rs (fun x => B x w)+cnt rs (fun x => C x w) := by
      apply Nat.le_trans _ (cnt_or ..)
      apply cnt_mono
      intro x _ h
      by_cases e : ys.length≤2^((t+1)*v)*cnt ys (P x)
      · exact Or.inl ⟨⟨h.1,e⟩,h.2⟩
      · exact Or.inr ⟨⟨h.1.1,by omega⟩,h.2⟩
    apply Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ sg))
    rw [total_add,Nat.mul_add]
    rw [Nat.pow_succ',Nat.mul_assoc] at a b
    unfold B C
    omega

theorem false_pos (layers : Layers ys rs P u v) (large : 16*u≤m) (hv : 4≤v) (pos : 0<v*u)
    (py : 0<ys.length) (enough : 4*A≤2^(v*u)) :
    4*A*total (samples ys m) (fun w => cnt rs (fun x => light ys P bad v x ∧ pass P x w))≤
      ys.length*(samples ys m).length := by
  have cap : rs.length≤2^((1+rs.length)*(v*u))*ys.length := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ py)
    apply Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (by omega)
      (Nat.le_mul_of_pos_right _ pos))
  have b := tail ys rs P bad layers large hv pos rs.length 1 (by decide) cap
  rw [Nat.one_mul,Nat.one_mul] at b
  exact Nat.le_trans (Nat.mul_le_mul_right _ enough) b

end All
end
end PathWeaverFormal.Roth.Restart.Cluster
