import PathWeaverFormal.Roth.Harmonics.Spectrum

/-! Dissociated blocks and the interval of possible coefficients of a new frequency. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m p q a b d t j : Nat} [NeZero n] {r : Primitive n} {x k : G n} {s : Real}

variable {xs ys : List (G n)} {V Z W : Part n} {u H c : Nat}

def insert (k : G n) (xs : List (G n)) : Nat → List (G n)
  | 0 => xs
  | i+1 => ((↑(2^i:Nat):G n)*k)::insert k xs i

theorem insert_length (k : G n) (xs : List (G n)) (a : Nat) :
    (insert k xs a).length=xs.length+a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [insert,List.length_cons,ih];omega

theorem in_block {z : G n} (h : z ∈ insert k xs a) :
    z ∈ xs ∨ ∃ i, i<a ∧ z=(↑(2^i:Nat):G n)*k := by
  induction a with
  | zero => exact Or.inl h
  | succ a ih =>
    rw [insert,List.mem_cons] at h
    rcases h with e|m
    · exact Or.inr ⟨a,by omega,e⟩
    rcases ih m with l|⟨i,q,f⟩
    · exact Or.inl l
    exact Or.inr ⟨i,by omega,f⟩

theorem translated (pos : 2^p≤j)
    (good : ∀ i : Nat, j<i+2^p → i<j+2^p → r.Away V xs ((↑i:G n)*k)) :
    r.Away V (insert k xs p) ((↑j:G n)*k) := by
  induction p generalizing j with
  | zero => exact good _ (by omega) (by omega)
  | succ p ih =>
    rw [insert,Away]
    rw [Nat.pow_succ] at pos good
    have eq : (↑j:G n)*k-(↑(2^p:Nat):G n)*k=(↑(j-2^p):G n)*k := by
      have l : (↑(j-2^p):G n)+(↑(2^p:Nat):G n)=(↑j:G n) := by
        rw [← Semiring.natCast_add,Nat.sub_add_cancel (by omega)]
      grind only
    rw [eq,← Semiring.right_distrib,← Semiring.natCast_add]
    exact ⟨ih (by omega) (by intros;apply good <;> omega),
      ih (by omega) (by intros;apply good <;> omega),ih (by omega) (by intros;apply good <;> omega)⟩

theorem negative (good : r.Away V xs k) : r.Away V xs (-k) := by
  induction xs generalizing k with
  | nil =>
    rw [Away] at good ⊢
    simpa only [Spec,r.coeff_neg,C.mag_conj] using good
  | cons i l ih =>
    rw [Away] at good ⊢
    rw [show -k+i= -(k-i) by grind only,show -k-i= -(k+i) by grind only]
    exact ⟨ih good.1,ih good.2.2,ih good.2.1⟩

theorem add_block (old : r.Independent V xs)
    (far : ∀ i : Nat, 0<i → i<2^a → r.Away V xs ((↑i:G n)*k)) :
    r.Independent V (insert k xs a) := by
  induction a with
  | zero => exact old
  | succ a ih =>
    have p := Nat.two_pow_pos a
    rw [Nat.pow_succ] at far
    have e := translated (xs:=xs) (k:=k) (Nat.le_refl (2^a))
      (fun i h l => far i (by omega) (by omega))
    rw [insert,Independent]
    exact ⟨ih (fun i h l => far i h (by omega)),e,negative e⟩

end
end PathWeaverFormal.Roth.Restart.Harmonics
