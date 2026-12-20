import PathWeaverFormal.Roth.Energy
import PathWeaverFormal.Roth.Dyadic

/-!
Integer energy records. Clipping to zero when no set has energy above
one avoids taking logarithms. Only positive records need a witness.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n k j u s d L : Nat} {A B V S W X Y : Part n}

def Loss (W X : Part n) (d : Nat) := W.xs.length ≤ 2^d*X.xs.length

theorem Loss.trans (h : Loss W X u) (l : Loss X Y s) : Loss W Y (u+s) := by
  unfold Loss
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ l)

theorem Loss.more (h : Loss W X u) (le : u≤s) : Loss W X s :=
  Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))

theorem Loss.cast (h : Loss W X u) : W.size≤dy u*X.size := dy.upper h

theorem Loss.refl (W : Part n) : Loss W W 0 := by
  unfold Loss;rw [Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _

theorem Loss.combine {Z : Part n} (h : Loss W X u) (l : Loss Y Z s)
    (jump : 2^j*X.xs.length≤Y.xs.length) (budget : u+s≤d+j) : Loss W Z d := by
  unfold Loss
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  calc
    _ ≤ 2^j*(2^u*X.xs.length) := Nat.mul_le_mul_left _ h
    _ = 2^u*(2^j*X.xs.length) := Nat.mul_left_comm _ _ _
    _ ≤ 2^u*(2^s*Z.xs.length) := Nat.mul_le_mul_left _ (Nat.le_trans jump l)
    _ = 2^(u+s)*Z.xs.length := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 2^(d+j)*Z.xs.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) budget)
    _ = _ := by rw [Nat.add_comm d j,Nat.pow_add,Nat.mul_assoc]

theorem energy_cap (size : Loss B A L) (X : Part n) : energy A B X≤dy L := by
  apply le_trans (energy_le _ _ _)
  have := R.mulR size.cast A.w0
  rw [Semiring.mul_assoc,A.sw,Semiring.mul_one] at this
  exact this

namespace Record

def Witness (A B W V : Part n) (k d j : Nat) :=
  ∃ X : Part n, X ⊆ V ∧ Loss W X d ∧ dy j≤energy A B X^k

theorem last (P : Nat → Prop) (m : Nat) :
    ∃ t, t≤m ∧ (0<t → P t) ∧ ∀ j, j≤m → P j → j≤t := by
  induction m with
  | zero => exact ⟨0,by omega,by omega,by intro;omega⟩
  | succ m ih =>
    by_cases e : P (m+1)
    · exact ⟨m+1,by omega,fun _ => e,by intro;omega⟩
    · obtain ⟨t,a,b,c⟩ := ih
      refine ⟨t,by omega,b,fun j l h => c j ?_ h⟩
      have : j≠m+1 := fun r => e (r ▸ h)
      omega

def value (A B W V : Part n) (L k d : Nat) :=
  choose (last (Witness A B W V k d) (L*k))

theorem bound (A B W V : Part n) (L k d : Nat) : value A B W V L k d≤L*k :=
  (choose_spec (last _ _)).1

theorem realize (p : 0<value A B W V L k d) :
    Witness A B W V k d (value A B W V L k d) :=
  (choose_spec (last _ _)).2.1 p

theorem witness_le (size : Loss B A L) (e : Witness A B W V k d j) :
    j≤value A B W V L k d := by
  apply (choose_spec (last (Witness A B W V k d) (L*k))).2.2 j _ e
  obtain ⟨X,_,_,h⟩ := e
  apply dy.le_iff.mp
  rw [dy.mul]
  exact le_trans h (R.pow_le (cross_nonneg _ _ _ _) (energy_cap size X) _)

theorem cap (size : Loss B A L) (sub : X ⊆ V) (loss : Loss W X d) :
    energy A B X^k<dy (value A B W V L k d+1) := by
  apply Classical.byContradiction
  intro no
  have t : dy (value A B W V L k d+1)≤energy A B X^k := by grind only
  have := witness_le size (V := V) (k := k) (d := d) (j := value A B W V L k d+1)
    ⟨X,sub,loss,t⟩
  omega

theorem monotone (size : Loss B A L) (sub : V ⊆ S) (le : d≤s) :
    value A B W V L k d≤value A B W S L k s := by
  by_cases h : 0<value A B W V L k d
  · obtain ⟨X,hx,l,t⟩ := realize h
    exact witness_le size ⟨X,Part.trans hx sub,l.more le,t⟩
  · omega

theorem jump (pk : 0<k) (size : Loss B A L)
    (e : dy (value A B W V L k d)≤energy A B X^k)
    (sub : Y ⊆ S) (loss : Loss W Y s)
    (step : value A B W S L k s < value A B W V L k d+k*u) :
    energy A B Y ≤ dy u*energy A B X := by
  apply R.of_pow (R.mul0 (dy.nn _) (cross_nonneg _ _ _ _)) pk
  rw [CommSemiring.mul_pow]
  have hv := cap (k := k) size sub loss
  apply le_trans (le_of_lt hv)
  apply le_trans (dy.mono step)
  rw [dy.add,Nat.mul_comm k,dy.mul,CommRing.mul_comm]
  exact R.mulL e (R.pow0 (dy.nn _) _)

end Record
end
end PathWeaverFormal.Roth
