import PathWeaverFormal.Roth.Extension

/-!
A common chain of enlargements. The adjacent pair is flat at all
the energy levels and leaves room for both shifts used in sampling.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b e q j : Nat} [NeZero n] {A B : Part n}
namespace Primitive
variable {r : Primitive n} {Γ : List (G n)}

namespace Reg
variable (P : r.Reg Γ b e)

def chain (j : Nat) := r.ball Γ (P.radius+(j:Real)*rad (e+2*step b))

theorem base (j : Nat) : P.B ⊆ P.chain j :=
  r.mono_ball P.rn (by have := R.mul0 (R.nat0 j) (rad.nn (e+2*step b));grind only) Γ

private theorem c0 (j : Nat) : 0≤P.radius+(j:Real)*rad (e+2*step b) := by
  have := P.rn
  have := R.mul0 (R.nat0 j) (rad.nn (e+2*step b))
  grind only

theorem next (j : Nat) : P.chain j ⊆ P.chain (j+1) := by
  apply r.mono_ball (P.c0 j)
  rw [Semiring.natCast_succ]
  have := rad.nn (e+2*step b)
  grind only

theorem last (p : Scale b q) (l : j≤q^6) : P.chain j ⊆ P.I := by
  have le := Nat.le_trans (Nat.le_trans l (Nat.pow_le_pow_right p.pos (by decide : 6≤20))) p.spare
  have a := rad.spare le (show e+step b+step b≤e+2*step b by omega)
  have := rad.half (e+step b)
  apply r.mono_ball (P.c0 j)
  grind only

theorem move (j : Nat) (x) (hx : x ∈ P.chain j) {y}
    (h : ∀ i ∈ Γ, r.gap i y≤rad (e+2*step b)) : x+y ∈ P.chain (j+1) := by
  apply r.enter
  intro i hi
  have := r.bounds (P.c0 j) hx i hi
  have := h i hi
  have := r.gap_add i x y
  rw [Semiring.natCast_succ]
  grind only

theorem capture (p : Scale b q) (len : Γ.length≤q^20) (loss : Loss B A (q^2))
    (high : (5/4:Real)^High.exponent (q^2) ≤ moment A B P.B P.B (High.exponent (q^2))) :
    r.Capture A B b q Γ.length (e+7*step b) := by
  obtain ⟨T⟩ := p.regular r len (e+3*step b)
  obtain ⟨j,l,f⟩ := plateau p.pq loss P.B P.chain (fun i _ => P.next i)
  have sc := P.last p (show j≤q^6 by omega)
  have u := Part.trans (P.last p (show j+1≤q^6 by omega)) P.ie
  have size := Nat.le_trans (Part.length_le u) P.twice
  obtain ⟨v,h,M,a,X,Y,reg,c⟩ := crop p.pq p.hb p.eq loss (P.base j) f size high
  have plus (y) (hy : y ∈ P.chain j) (z) (hz : z ∈ T.B) : y+z ∈ P.chain (j+1) :=
    P.move j y hy (fun i hi => le_trans (T.inside hz _ hi) (rad.mono (by omega)))
  have diff (x) (hx : x ∈ P.chain j) (z) (hz : z ∈ T.B) (t) (ht : t ∈ T.B) :
      x+(z-t) ∈ P.chain (j+1) := by
    apply P.move j x hx
    intro i hi
    have := T.inside hz i hi
    have := T.inside ht i hi
    have := r.gap_sub i z t
    have := p.sb
    have := rad.twice (show e+2*step b+1≤e+3*step b by omega)
    grind only
  obtain ⟨Z,t,s⟩ := smooth_crop p.pq p.hb reg c size plus diff
  have st : Smoothed A B P.B P.I T.B q v h M a X Y Z t :=
    { s with px := Part.trans s.px sc }
  exact realize p len P T (r.survey p.pq p.hb p.eq reg st)

#print axioms capture
end Reg
end Primitive
end
end PathWeaverFormal.Roth
