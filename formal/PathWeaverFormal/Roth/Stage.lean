import PathWeaverFormal.Roth.Double

/-! Unconditional one-step increment, or a terminal volume bound. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b q L e : Nat} {A D B : Part n} {a : Real}

theorem reserve (h : 2≤dy L*a) (den : 1023/1024*a≤rel A B) : Loss B A L := by
  have := R.mulL den (dy.nn L)
  apply rel.loss
  grind only

namespace Primitive
variable [NeZero n] {r : Primitive n} {w : G n} {Γ : List (G n)}
namespace Reg
variable (P : r.Reg Γ b e) (Q : r.Reg Γ b (e+2*step b)) (R2 : r.Reg Γ b (e+4*step b))

private theorem pair (ab : A ⊆ P.B) :
    (∃ t, slack*rel A P.B≤level A Q.B t) ∨ (∃ t, slack*rel A P.B≤level A R2.B t) ∨
    ∃ t, Twin A P.B Q.B R2.B t := by
  exact common (fun x hx => P.difference Q (by omega) x (ab hx))
    (fun x hx => P.difference R2 (by omega) x (ab hx)) P.small

private theorem main_case (half : w+w=1) (p : Scale b q) (len : Γ.length≤q^20)
    (free : Free A) (dense : 2≤dy (q^2)*rel A P.B)
    (many : 2^(q^2+q^2+4)≤Q.B.xs.length) {t} (twin : Twin A P.B Q.B R2.B t) :
    r.Update b q Γ.length e (rel A P.B) := by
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
  have ll : (Γ.map (·*w)).length≤q^20 := by rw [List.length_map];exact len
  obtain ⟨W⟩ := p.regular r ll (e+6*step b)
  have high := Q.trigger R2 W half (by omega) (by omega) (Nat.pow_pos p.pos)
    fx sub lx yx sub' ly many
  have g := W.capture p ll lx high
  rw [List.length_map,show e+6*step b+7*step b=e+13*step b by omega] at g
  exact update h u fx g

theorem stage (half : w+w=1) (p : Scale b q) (len : Γ.length≤q^20)
    (ab : A ⊆ P.B) (free : Free A) (dense : 2≤dy (q^2)*rel A P.B) :
    n ≤ 2^(overhead*q^2+Γ.length*(6*(e+2*step b+2))) ∨
    r.Update b q Γ.length e (rel A P.B) := by
  obtain ⟨B1⟩ := p.regular r len (e+2*step b)
  obtain ⟨B2⟩ := p.regular r len (e+4*step b)
  by_cases h : 2^(q^2+q^2+4)≤B1.B.xs.length
  · right
    rcases P.pair B1 B2 ab with a|a|⟨t,twin⟩
    · exact early B1 (by omega) free a
    · exact early B2 (by omega) free a
    · exact P.main_case B1 B2 half p len free dense h twin
  · left
    have k := Nat.pow_pos (n:=2) p.pos
    have small : B1.B.xs.length≤2^(overhead*q^2) := by
      apply Nat.le_trans (Nat.le_of_not_ge h)
      exact Nat.pow_le_pow_right (by decide) (by unfold overhead;omega)
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.le_trans B1.volume (Nat.mul_le_mul_left _ small)

#print axioms stage
end Reg
end Primitive
end
end PathWeaverFormal.Roth
