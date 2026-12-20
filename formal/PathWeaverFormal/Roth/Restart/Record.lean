import PathWeaverFormal.Roth.Restart.Sift

/-! Extrema over subsets of a prescribed minimum size, measured relative to W. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n k j u s d L : Nat} {A : Source n} {B V S W X Y : Part n}
namespace Record
open Roth.Record (last)

def Witness (A : Source n) (B W V : Part n) (k d j : Nat) :=
  ∃ X : Part n, X ⊆ V ∧ Loss W X d ∧ dy j≤energy A B X^k

def value (A : Source n) (B W V : Part n) (L k d : Nat) :=
  choose (last (Witness A B W V k d) (L*k))

theorem bound (A : Source n) (B W V : Part n) (L k d : Nat) : value A B W V L k d≤L*k :=
  (choose_spec (last _ _)).1

theorem realize (p : 0<value A B W V L k d) :
    Witness A B W V k d (value A B W V L k d) :=
  (choose_spec (last _ _)).2.1 p

theorem witness_le (size : Price A B L) (e : Witness A B W V k d j) :
    j≤value A B W V L k d := by
  apply (choose_spec (last (Witness A B W V k d) (L*k))).2.2 j _ e
  obtain ⟨X,_,_,h⟩ := e
  apply dy.le_iff.mp
  rw [dy.mul]
  exact le_trans h (R.pow_le (cross_nonneg _ _ _ _) (energy_cap size X) _)

theorem cap (size : Price A B L) (sub : X ⊆ V) (loss : Loss W X d) :
    energy A B X^k<dy (value A B W V L k d+1) := by
  apply Classical.byContradiction
  intro no
  have t : dy (value A B W V L k d+1)≤energy A B X^k := by grind only
  have := witness_le size (V := V) (k := k) (d := d) (j := value A B W V L k d+1)
    ⟨X,sub,loss,t⟩
  omega

theorem monotone (size : Price A B L) (sub : V ⊆ S) (le : d≤s) :
    value A B W V L k d≤value A B W S L k s := by
  by_cases h : 0<value A B W V L k d
  · obtain ⟨X,hx,l,t⟩ := realize h
    exact witness_le size ⟨X,Part.trans hx sub,l.more le,t⟩
  · omega

theorem jump (pk : 0<k) (size : Price A B L)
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

def Flat (A : Source n) (B W V U : Part n) (h k D : Nat) :=
  ∀ d, d≤D → Record.value A B W U h k d=Record.value A B W V h k d

theorem plateau {h D m : Nat} (p : Price A B h) (W : Part n) (V : Nat → Part n)
    (up : ∀ i, i<m → V i ⊆ V (i+1)) (room : (D+1)*(h*k)<m) :
    ∃ i, i<m ∧ Flat A B W (V i) (V (i+1)) h k D := by
  obtain ⟨i,l,t⟩ := simultaneous (fun i => Record.value A B W (V i) h k)
    (fun i hi _ _ => Record.monotone p (up i hi) (Nat.le_refl _))
    (fun _ => Record.bound _ _ _ _ _ _ _) room
  exact ⟨i,l,fun d hd => t d (by omega)⟩
end
end PathWeaverFormal.Roth.Restart
