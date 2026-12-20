import PathWeaverFormal.Roth.Density

/-! Passing from spectral mass to a multiplicative increase in local
density. The same integer power measures small and large increases. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical RothBudget
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b q d e j l g : Nat} {a m y : Real}

def Lift (g : Nat) (a y : Real) := dy g*a^(65536:Nat)≤y^(65536:Nat)

theorem Lift.improve (p : 0≤a) (t : 0≤y) (u : Lift g a y) : a≤y := by
  apply R.of_pow t (show 0<65536 by decide)
  have l := R.mulR (dy.one_le g) (R.pow0 p 65536)
  rw [Semiring.one_mul] at l
  exact le_trans l u

theorem Lift.from_slack (p : 0≤a) (h : slack*a≤y) : Lift 1 a y := by
  have s := slack_growth (by decide : 65536*1≤65536)
  have k := R.pow_le (R.mul0 (by unfold slack;grind only) p) h 65536
  rw [CommSemiring.mul_pow] at k
  exact le_trans (R.mulR s (R.pow0 p _)) k

theorem Lift.reward (p : 0≤a) (pm : 0≤m) (h : Reward g m) (le : 99/100*m*a≤y) :
    Lift g a y := by
  have l := R.pow_le (dy.nn _) h 1024
  rw [← dy.mul,← pow_mul,show 64*1024=65536 by decide] at l
  have b := le_trans (dy.mono (show g≤g*1024 by omega)) l
  have t := R.pow_le (R.mul0 (R.mul0 (by clear b l;grind only : (0:Real)≤99/100) pm) p) le 65536
  rw [CommSemiring.mul_pow] at t
  exact le_trans (R.mulR b (R.pow0 p _)) t

variable [NeZero n] {S D A B : Part n}
namespace Primitive
variable {r : Primitive n} {Γ : List (G n)}

omit [NeZero n] in
theorem quiet (h : r.Still S d D) (k) (e : r.Spec S d k) :
    511/512≤(r.coeff D k).norm := by
  have u : (r.coeff D k-1).mag≤1/1024 := by
    have le := D.complex_mag (fun x => r.char k x-1)
    rw [Part.complex_sub,D.complex_const] at le
    exact le_trans le (Part.avg_hi (fun x hx => h x hx _ e))
  have v := C.dist_add (1:C) (r.coeff D k) 0
  rw [C.dist_flip 1 (r.coeff D k),show (1:C)-0=1 by grind only,show r.coeff D k-0=r.coeff D k by grind only,
    C.mag_one] at v
  have l : 1023/1024≤(r.coeff D k).mag := by grind only
  have t := R.mono l l (by grind only) (C.mag_nonneg _)
  rw [C.sq_mag] at t
  grind only

theorem retained (A B : Part n) (h : r.Still S d D) :
    511/512*r.mass A B S d≤energy A B D := by
  rw [r.energy_series]
  unfold mass whole
  rw [← sm.mul]
  apply sm.le
  intro k _
  unfold mask
  split
  · rename_i e
    have := R.mulL (quiet h k e) (r.weight0 A B k)
    grind only
  · rw [Semiring.mul_zero,← C.sq_mag]
    exact R.mul0 (r.weight0 A B k) (R.sq _)

theorem peak (t : 0<a) (den : 1023/1024*a≤rel A B)
    (h : r.Still S d D) (g1 : Reward g (r.mass A B S d)) :
    ∃ z, 0<level A D z ∧ Lift g a (level A D z) := by
  have m := r.mask_weight A B S (d:Real)
  have h1 := retained A B h
  obtain ⟨z,l⟩ := peak_energy A B D
  have u := le_trans (R.mulR h1 (rel.nn _ _)) l
  have v := R.mulL den m
  have am := R.mul0 m (le_of_lt t)
  have lift := Lift.reward (le_of_lt t) m g1 (show 99/100*r.mass A B S d*a≤level A D z
    by grind only)
  have pp : 0≤level A D z := by grind only
  exact ⟨z,lt_of_lt_of_le t (lift.improve (le_of_lt t) pp),lift⟩

/-- One successful update. The frequencies may have been carried
through the inverse doubling map before the new list was appended. -/
def Update (r : Primitive n) (b q l e : Nat) (a : Real) :=
  ∃ (x : Phase) (j : Nat) (Λ : List (G n)) (P : r.Reg Λ b j) (X : Part n),
    j≤e+13*step b ∧ Λ.length≤l+overhead*rank b q x ∧
    X ⊆ P.B ∧ Free X ∧ Lift (gain b q x) a (rel X P.B)

theorem update (t : 0<a) (den : 1023/1024*a≤rel A B)
    (free : Free A) (c : r.Capture A B b q l (e+13*step b)) :
    r.Update b q l e a := by
  obtain ⟨x,Λ,D,S,d,len,st,g⟩ := c
  obtain ⟨z,p,h⟩ := peak t den st g
  obtain ⟨X,sub,f,rho,_⟩ := level.localize free p
  exact ⟨x,_,Λ,D,X,Nat.le_refl _,len,sub,f,rho ▸ h⟩

theorem early (P : r.Reg Γ b j) (le : j≤e+13*step b) (free : Free A)
    (t : ∃ z, slack*rel A B≤level A P.B z) :
    r.Update b q Γ.length e (rel A B) := by
  obtain ⟨z,h⟩ := t
  have p := lt_of_lt_of_le (R.mulP (by unfold slack;grind only) (rel.pos _ _)) h
  obtain ⟨X,sub,f,rho,_⟩ := level.localize free p
  refine ⟨.low,j,Γ,P,X,le,by omega,sub,f,?_⟩
  rw [rho]
  exact Lift.from_slack (rel.nn _ _) h

#print axioms update
end Primitive
end
end PathWeaverFormal.Roth
