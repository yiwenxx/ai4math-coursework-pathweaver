import PathWeaverFormal.Roth.Ball

/-!
Discrete one-sided regularity suffices. An inner radius, a slightly
larger radius and a bound for their volume ratio are kept together.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b e s j m k : Nat} {ρ σ : Real}

def rad (j : Nat) := (dy j)⁻¹
def step (b : Nat) := 256*b+1

namespace rad

theorem pos (j : Nat) : 0<rad j := R.invP (dy.pos _)
theorem nn (j : Nat) : 0≤rad j := le_of_lt (pos _)
theorem cancel (j : Nat) : dy j*rad j=1 :=
  Field.mul_inv_cancel (Ne.symm (ne_of_lt (dy.pos j)))

theorem shift (j m : Nat) : dy m*rad (j+m)=rad j := by
  have h := cancel (j+m)
  rw [dy.add,Semiring.mul_assoc] at h
  exact le_antisymm (R.cancelL (dy.pos j) (le_of_eq (h.trans (cancel j).symm)))
    (R.cancelL (dy.pos j) (le_of_eq ((cancel j).trans h.symm)))

theorem half (j : Nat) : 2*rad (j+1)=rad j := by
  rw [← dy.one,shift]

theorem mono (h : j≤m) : rad m≤rad j := by
  apply R.cancelL (dy.pos j)
  rw [cancel,← cancel m]
  exact R.mulR (dy.mono h) (nn _)

theorem at_most (j : Nat) : rad j≤1 := by
  have := mono (show 0≤j by omega)
  have e := cancel 0
  rw [dy.zero] at e
  grind only

theorem budget (h : m≤2^k) (l : j+k≤e) : (m:Real)*rad e≤rad j := by
  have a := R.nat_le.mpr h
  rw [dy.cast] at a
  exact le_trans (R.mono a (mono l) (R.nat0 _) (nn _)) (le_of_eq (shift _ _))

theorem twice (h : j+1≤m) : 2*rad m ≤ rad j :=
  le_trans (R.mulL (mono h) (by grind only)) (le_of_eq (half j))

theorem fourth (h : j+2≤m) : 4*rad m ≤ rad j := by
  have a := twice (show j+1+1≤m by omega)
  have b := half j
  grind only

theorem spare {t : Nat} (h : t≤2^(256*b)) (l : j+step b≤e) :
    2*((t:Real)*rad e)≤rad j := by
  have a := budget h (show j+1+256*b≤e by unfold step at l;omega)
  have := half j
  grind only

end rad

def slack : Real := 1+1/65536

theorem slack_growth (h : 65536*k≤m) : dy k≤slack^m := by
  have a := dy.bernoulli (by grind only : (0:Real)≤1/65536) 65536
  change 1+(65536:Real)*(1/65536)≤slack^65536 at a
  have e : (2:Real)≤slack^65536 := by grind only
  have c := R.pow_le (by grind only) e k
  rw [← pow_mul] at c
  exact le_trans c (R.pow_mono (by unfold slack;grind only) h)

private theorem ratio (f : Nat → Real) (p : 0<f 0)
    (l : f m≤dy k*f 0) (h : 65536*(k+1)≤m) :
    ∃ i, i<m ∧ f (i+1)≤slack*f i := by
  apply Classical.byContradiction
  intro no
  have grow (i : Nat) (a : i≤m) : slack^i*f 0≤f i := by
    induction i with
    | zero => rw [Semiring.pow_zero,Semiring.one_mul];exact le_refl _
    | succ i ih =>
      have b := R.mulL (ih (by omega)) (by unfold slack;grind only : 0≤slack)
      have c : ¬ f (i+1)≤slack*f i := fun e => no ⟨i,by omega,e⟩
      rw [Semiring.pow_succ]
      grind only
  have := grow m (by omega)
  have := R.mulR (slack_growth h) (le_of_lt p)
  have := R.strictR (dy.strict (show k<k+1 by omega)) p
  grind only

namespace Primitive
variable [NeZero n] {r : Primitive n} {Γ : List (G n)} {x : G n}

structure Reg (r : Primitive n) (Γ : List (G n)) (b e : Nat) where
  radius : Real
  lo : rad (e+1) ≤ radius
  hi : radius ≤ rad e
  close : (r.ball Γ (radius+rad (e+step b))).size ≤ slack*(r.ball Γ radius).size

theorem tune (r : Primitive n) (Γ : List (G n)) (b e : Nat)
    (room : 65536*(6*Γ.length+1)≤2^(256*b)) : Nonempty (r.Reg Γ b e) := by
  let t := 2^(256*b)
  let a := rad (e+step b)
  let v := fun i : Nat => rad (e+1)+(i:Real)*a
  let f := fun i => (r.ball Γ (v i)).size
  have z : v 0=rad (e+1) := by unfold v;rw [Semiring.natCast_zero];grind only
  have top : v t=2*rad (e+1) := by
    have g : (t:Real)*a=rad (e+1) := by
      unfold t a
      rw [dy.cast,show e+step b=e+1+256*b by unfold step;omega,rad.shift]
    unfold v
    rw [g]
    grind only
  have u : f t≤dy (6*Γ.length)*f 0 := by
    unfold f
    rw [z,top]
    exact (r.doubling Γ (rad.nn _)).cast
  obtain ⟨i,l,p⟩ := ratio f (Part.sp _) u room
  have l1 : rad (e+1)≤v i := by
    have := R.mul0 (R.nat0 i) (show 0≤a from rad.nn _)
    unfold v;grind only
  have l2 : v i≤rad e := by
    have g := R.mulR (R.nat_le.mpr (Nat.le_of_lt l)) (show 0≤a from rad.nn _)
    rw [rad.half] at top
    unfold v at top ⊢
    grind only
  refine ⟨v i,l1,l2,?_⟩
  have e1 : v i+rad (e+step b)=v (i+1) := by
    unfold v a;rw [Semiring.natCast_succ];grind only
  rw [e1]
  exact p

namespace Reg
variable (P : r.Reg Γ b e)

def B := r.ball Γ P.radius
def E := r.ball Γ (P.radius+rad (e+step b))
def I := r.ball Γ (P.radius+rad (e+step b+1))
def Z := r.ball Γ (rad (e+step b))

theorem rp : 0<P.radius := lt_of_lt_of_le (rad.pos _) P.lo
theorem rn : 0≤P.radius := le_of_lt P.rp
theorem sub : P.B ⊆ P.E := r.mono_ball P.rn (by have := rad.nn (e+step b);grind only) Γ
theorem bi : P.B ⊆ P.I := r.mono_ball P.rn (by have := rad.nn (e+step b+1);grind only) Γ
theorem ie : P.I ⊆ P.E :=
  r.mono_ball (by have := P.rn;have := rad.nn (e+step b+1);grind only)
    (by have := rad.mono (show e+step b≤e+step b+1 by omega);grind only) Γ

theorem inside (h : x ∈ P.B) (k : G n) (hk : k ∈ Γ) : r.gap k x≤rad e :=
  le_trans (r.bounds P.rn h k hk) P.hi

theorem near (h : x ∈ P.I) (k : G n) (hk : k ∈ Γ) :
    r.gap k x≤P.radius+rad (e+step b+1) :=
  r.bounds (by have := P.rn;have := rad.nn (e+step b+1);grind only) h k hk

theorem small : P.E.size ≤ slack*P.B.size := P.close

theorem twice : P.E.xs.length ≤ 2*P.B.xs.length := by
  apply R.nat_le.mp
  rw [Semiring.natCast_mul]
  exact le_trans P.small (R.mulR (by change slack≤2;unfold slack;grind only) P.B.s0)

theorem plus (x) (hx : x ∈ P.B) {y} (l : ∀ k ∈ Γ, r.gap k y≤rad (e+step b)) :
    x+y ∈ P.E := by
  apply r.enter
  intro k hk
  have := r.gap_add k x y
  have := r.bounds P.rn hx k hk
  have := l k hk
  grind only

theorem minus (x) (hx : x ∈ P.B) {y} (l : ∀ k ∈ Γ, r.gap k y≤rad (e+step b)) :
    x-y ∈ P.E := by
  rw [show x-y=x+ -y by grind only]
  exact P.plus _ hx (fun k hk => by rw [r.gap_neg];exact l k hk)

theorem spectrum (h : ∀ i ∈ Γ, r.gap i x≤rad (e+step b)) :
    ∀ k, r.Spec P.B 2 k → r.gap k x≤1/2048 := by
  intro k a
  exact r.auxiliary P.sub (fun y hy => P.plus y hy h) (le_trans P.small
    (R.mulR (by unfold slack;grind only) P.B.s0)) a

theorem volume : n ≤ 2^(Γ.length*(6*(e+2)))*P.B.xs.length := by
  apply r.volume Γ P.rn
  have l := R.mulL P.lo (dy.nn (e+1))
  rw [rad.cancel] at l
  rw [show e+2=e+1+1 by omega,dy.add,dy.one]
  grind only

end Reg
end Primitive
end
end PathWeaverFormal.Roth
