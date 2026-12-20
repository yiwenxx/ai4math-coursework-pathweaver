import PathWeaverFormal.Roth.Restart.Rounds
import PathWeaverFormal.Roth.Stage

/-! Unconditional density increment with cost charged only to the last auxiliary spectrum. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b e l j : Nat} {A D B : Part n} {a : Real}
variable [NeZero n] {r : Primitive n} {w : G n} {Γ : List (G n)}

theorem capture (W : r.Reg Γ (4*b) e) (hb : 8≤b) (len : Γ.length≤base b^20)
    (loss : Loss B A (base b^2))
    (high : (5/4:Real)^High.exponent (base b^2) ≤
      Roth.moment A B W.B W.B (High.exponent (base b^2))) :
    Capture r A B b Γ.length (e+delay b) := by
  have p : Index b b := ⟨hb,Nat.le_refl _⟩
  obtain ⟨T⟩ := (scale hb).regular r len (e+3*step (4*b))
  obtain ⟨X,⟨sub,h⟩,g⟩ := start_energy (Nat.pow_pos (base_pos b)) loss high
  have le : base b^2*High.exponent (base b^2)+2≤entry b b := by
    apply Nat.le_trans _ p.entry_lower
    rw [show base b^2*High.exponent (base b^2)=16*base b^4 by unfold High.exponent;grind only]
    have := Nat.pow_pos (n:=4) (base_pos b)
    omega
  have seed : Seed (.start A) B W.B (W.chain 0) b b := by
    refine ⟨X,Part.trans sub (W.base _),(show Loss W.B X _ from h).more le,?_⟩
    apply le_trans (target_hi b)
    change (9/8:Real)≤Roth.energy A B X
    apply R.of_pow (Roth.cross_nonneg _ _ _ _) (by decide : 0<4)
    exact le_trans (by grind only) g
  apply rounds W T p len _ _ seed
  · exact fun k => le_of_eq (start r A B k)
  · rw [Nat.zero_add];exact travel hb
  · rw [initial_ht];exact Source.price_start loss

def duration (b : Nat) := 6*step (4*b)+delay b

/-- The outer iteration needs only a rank charge and a spatial delay. -/
def Method (r : Primitive n) (b k δ : Nat) :=
  ∀ {Γ : List (G n)} {e : Nat} {A B : Part n} (W : r.Reg Γ (4*b) e),
    8≤b → Γ.length≤base b^20 → Loss B A (base b^2) →
    (5/4:Real)^High.exponent (base b^2) ≤ Roth.moment A B W.B W.B (High.exponent (base b^2)) →
    CaptureAt r A B b Γ.length (e+δ) k

theorem old_method : Method r b (charge b) (delay b) :=
  fun W hb len l h => capture W hb len l h

variable {k δ : Nat}

def UpdateAt (r : Primitive n) (b l e k δ : Nat) (a : Real) :=
  ∃ (g j : Nat) (Λ : List (G n)) (P : r.Reg Λ (4*b) j) (X : Part n),
    0<g ∧ j≤e+(6*step (4*b)+δ) ∧ Λ.length≤l+k*g ∧
    X ⊆ P.B ∧ Free X ∧ Lift g a (rel X P.B)

theorem update_at (t : 0<a) (den : 1023/1024*a≤rel A B)
    (free : Free A) (c : CaptureAt r A B b l (e+(6*step (4*b)+δ)) k) :
    UpdateAt r b l e k δ a := by
  obtain ⟨g,Λ,D,z,pg,len,h⟩ := c
  have nn : 0≤smooth A D.B z := Part.avg_lo (fun _ _ => A.mu0 _)
  have rm := R.mul0 B.s0 nn
  have m := R.mulL den rm
  have eq : B.size*smooth A D.B z*rel A B=level A D.B z := by
    rw [CommRing.mul_comm B.size,Semiring.mul_assoc,rel.cancel,level,CommRing.mul_comm]
  have u := R.mulR rm (le_of_lt t)
  have lift := Lift.reward (le_of_lt t) rm h (show 99/100*(B.size*smooth A D.B z)*a≤level A D.B z
    by grind only)
  have pp := lt_of_lt_of_le t (lift.improve (le_of_lt t) (R.mul0 A.s0 nn))
  obtain ⟨X,sub,f,rho,_⟩ := level.localize free pp
  exact ⟨g,_,Λ,D,X,pg,Nat.le_refl _,len,sub,f,rho ▸ lift⟩

theorem early_at (P : r.Reg Γ (4*b) j) (le : j≤e+(6*step (4*b)+δ)) (free : Free A)
    (t : ∃ z, slack*rel A B≤level A P.B z) :
    UpdateAt r b Γ.length e k δ (rel A B) := by
  obtain ⟨z,h⟩ := t
  have p := lt_of_lt_of_le (R.mulP (by unfold slack;grind only) (rel.pos _ _)) h
  obtain ⟨X,sub,f,rho,_⟩ := level.localize free p
  refine ⟨1,j,Γ,P,X,by decide,le,by omega,sub,f,?_⟩
  rw [rho]
  exact Lift.from_slack (rel.nn _ _) h

def Update (r : Primitive n) (b l e : Nat) (a : Real) :=
  UpdateAt r b l e (charge b) (delay b) a

theorem update (t : 0<a) (den : 1023/1024*a≤rel A B)
    (free : Free A) (c : Capture r A B b l (e+duration b)) :
    Update r b l e a :=
  update_at t den free c

theorem early (P : r.Reg Γ (4*b) j) (le : j≤e+duration b) (free : Free A)
    (t : ∃ z, slack*rel A B≤level A P.B z) :
    Update r b Γ.length e (rel A B) :=
  early_at P le free t

variable (P : r.Reg Γ (4*b) e) (Q : r.Reg Γ (4*b) (e+2*step (4*b))) (R2 : r.Reg Γ (4*b) (e+4*step (4*b)))

private theorem common_pair (ab : A ⊆ P.B) :
    (∃ t, slack*rel A P.B≤level A Q.B t) ∨ (∃ t, slack*rel A P.B≤level A R2.B t) ∨
    ∃ t, Twin A P.B Q.B R2.B t := by
  exact common (fun x hx => P.difference Q (by omega) x (ab hx))
    (fun x hx => P.difference R2 (by omega) x (ab hx)) P.small

private theorem main_case (method : Method r b k δ) (half : w+w=1) (hb : 8≤b) (len : Γ.length≤base b^20)
    (free : Free A) (dense : 2≤dy (base b^2)*rel A P.B)
    (many : 2^(base b^2+base b^2+4)≤Q.B.xs.length) {t} (twin : Twin A P.B Q.B R2.B t) :
    UpdateAt r b Γ.length e k δ (rel A P.B) := by
  have p := scale hb
  have pb := p.sb
  have h := rel.pos A P.B
  have a := twin.1
  have c := twin.2
  obtain ⟨X,sub,fx,rho,eq⟩ := level.localize free
    (show 0<level A Q.B t by grind only)
  obtain ⟨Y,sub',_,eta,eq'⟩ := level.localize free
    (show 0<level A R2.B t by grind only)
  have yx : Y ⊆ X := by
    intro i hi
    obtain ⟨l,m⟩ := (eq' i).mp hi
    exact (eq i).mpr ⟨Q.nested R2 (by omega) l,m⟩
  have u : 1023/1024*rel A P.B≤rel X Q.B := rho.symm ▸ a
  have v : 1023/1024*rel A P.B≤rel Y R2.B := eta.symm ▸ c
  have lx := reserve dense u
  have ly := reserve dense v
  have ll : (Γ.map (·*w)).length≤base b^20 := by rw [List.length_map];exact len
  obtain ⟨W⟩ := p.regular r ll (e+6*step (4*b))
  have high := Q.trigger R2 W half (by omega) (by omega) (Nat.pow_pos p.pos)
    fx sub lx yx sub' ly many
  have g := method W hb ll lx high
  rw [List.length_map,show e+6*step (4*b)+δ=e+(6*step (4*b)+δ) by omega] at g
  exact update_at h u fx g

theorem stage_with (method : Method r b k δ) (half : w+w=1) (hb : 8≤b) (len : Γ.length≤base b^20)
    (ab : A ⊆ P.B) (free : Free A) (dense : 2≤dy (base b^2)*rel A P.B) :
    n ≤ 2^(overhead*base b^2+Γ.length*(6*(e+2*step (4*b)+2))) ∨
    UpdateAt r b Γ.length e k δ (rel A P.B) := by
  have p := scale hb
  obtain ⟨B1⟩ := p.regular r len (e+2*step (4*b))
  obtain ⟨B2⟩ := p.regular r len (e+4*step (4*b))
  by_cases h : 2^(base b^2+base b^2+4)≤B1.B.xs.length
  · right
    rcases common_pair P B1 B2 ab with a|a|⟨t,twin⟩
    · exact early_at B1 (by omega) free a
    · exact early_at B2 (by omega) free a
    · exact main_case P B1 B2 method half hb len free dense h twin
  · left
    have k := Nat.pow_pos (n:=2) p.pos
    have small : B1.B.xs.length≤2^(overhead*base b^2) := by
      apply Nat.le_trans (Nat.le_of_not_ge h)
      exact Nat.pow_le_pow_right (by decide) (by unfold overhead;omega)
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.le_trans B1.volume (Nat.mul_le_mul_left _ small)

theorem stage (half : w+w=1) (hb : 8≤b) (len : Γ.length≤base b^20)
    (ab : A ⊆ P.B) (free : Free A) (dense : 2≤dy (base b^2)*rel A P.B) :
    n ≤ 2^(overhead*base b^2+Γ.length*(6*(e+2*step (4*b)+2))) ∨
    Update r b Γ.length e (rel A P.B) :=
  stage_with P old_method half hb len ab free dense

end
end PathWeaverFormal.Roth.Restart
