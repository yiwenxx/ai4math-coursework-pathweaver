import PathWeaverFormal.Roth.Harmonics.Radius

/-! The sampled mean has twice the logarithmic precision used for the next energy record. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n u : Nat} [NeZero n] {r : Primitive n} {Z D X Y A B : Part n}
    {P S : Source n} {M : Real} {t : G n}

def mask (r : Primitive n) (Z : Part n) (u : Nat) (f : G n → Real) (k : G n) :=
  if tall r Z u k then f k else 0

omit [NeZero n] in
theorem quiet_tall (h : Tracks r Z u D) (k) (e : tall r Z u k) :
    1-2*eps u≤(r.coeff D k).norm := by
  have close : (r.coeff D k-1).mag≤eps u := by
    have le := D.complex_mag (fun x => r.char k x-1)
    rw [Part.complex_sub,D.complex_const] at le
    exact le_trans le (Part.avg_hi (fun x hx => h x hx _ e))
  have v := C.dist_add (1:C) (r.coeff D k) 0
  rw [C.dist_flip 1 (r.coeff D k),show (1:C)-0=1 by grind only,
    show r.coeff D k-0=r.coeff D k by grind only,C.mag_one] at v
  have l : 1-eps u≤(r.coeff D k).mag := by grind only
  have := small u
  have s := R.mono l l (by grind only) (C.mag_nonneg _)
  rw [C.sq_mag] at s
  have := R.sq (eps u)
  grind only

theorem transmit_tall (h : Tracks r Z u D) (dom : Dominated r A B S) (eq : P.mu=smooth A D)
    (X Y : Part n) :
    2*((1-2*eps u)*whole (mask r Z u (Restart.pair r S B X Y))) ≤
    energy P B X + energy P B Y := by
  apply le_trans _ (Restart.pair_le r P B X Y)
  apply R.mulL _ (by grind only)
  unfold whole
  rw [← sm.mul]
  apply sm.le
  intro k _
  unfold mask
  split
  · rename_i e
    have v : (1-2*eps u)*Restart.weight r S B k≤Restart.weight r P B k := by
      rw [multiply r eq]
      have := small u
      rw [CommRing.mul_comm (r.weight A B k)]
      exact R.mono (quiet_tall h k e) (dom k) (by grind only) (r.weight0 _ _ _)
    unfold Restart.pair Primitive.scale
    rw [← Semiring.mul_assoc,← Semiring.mul_assoc]
    exact R.mulR (R.mulR v (C.mag_nonneg _)) (C.mag_nonneg _)
  · rw [Semiring.mul_zero]
    exact r.scale_nonneg _ (r.scale_nonneg _ (Restart.weight0 r _ _)) _

omit [NeZero n] in
theorem truncate (r : Primitive n) (Z : Part n) (u : Nat)
    {f : G n → Real} (p : ∀ i, 0≤f i) :
    dy (u+1)*whole (r.scale Z f)≤whole (mask r Z u f)+(dy (u+1)-1)*whole f := by
  unfold whole
  rw [← sm.mul,← sm.mul,← sm.add]
  apply sm.le
  intro k _
  have nn := p k
  unfold mask
  split
  · have := R.mulL (r.scale_le Z p k) (dy.nn (u+1));grind only
  · rename_i out
    unfold tall at out
    have := R.mulR (by grind only : 1≤dy (u+1)*(1-(r.coeff Z k).mag)) nn
    unfold Primitive.scale
    grind only

theorem transmit (track : Tracks r Z u D) (dom : Dominated r A B S) (eq : P.mu=smooth A D)
    (pm : 0≤M)
    (ex : energy S B X≤(1+eps (2*u))*M) (ey : energy S B Y≤(1+eps (2*u))*M)
    (low : (1-7*eps (2*u))*M≤shifted S B X Y Z t) :
    (1-18*eps u)*M≤energy P B X ∨ (1-18*eps u)*M≤energy P B Y := by
  have h := le_trans low (Restart.shifted_le r S B X Y Z t)
  have e := Restart.pair_le r S B X Y
  have cut := truncate r Z u (r.scale_nonneg X (r.scale_nonneg Y (Restart.weight0 r S B)))
  have mass : (1-16*eps u)*M≤whole (mask r Z u (Restart.pair r S B X Y)) := by
    have a := R.mulL h (dy.nn (u+1))
    have b := dy.mono (show 0≤u+1 by omega)
    rw [dy.zero] at b
    have c := R.mulL (by grind only : whole (Restart.pair r S B X Y)≤(1+eps (2*u))*M)
      (show 0≤dy (u+1)-1 by grind only)
    have d : dy (u+1)*eps (2*u)=2*eps u := by
      rw [dy.add,dy.one,CommRing.mul_comm _ (2:Real),Semiring.mul_assoc]
      change 2*(dy u*rad (10+2*u))=2*rad (10+u)
      rw [show 10+2*u=10+u+u by omega,rad.shift]
    have f := R.mul0 (le_of_lt (ep (2*u))) pm
    have g := congrArg (fun z => z*M) d
    unfold Restart.pair at *
    grind only
  have prec := small u
  have tr := transmit_tall track dom eq X Y
  have w := R.mulL mass (by grind only : 0≤1-2*eps u)
  have := R.mul0 (R.sq (eps u)) pm
  grind only

end
end PathWeaverFormal.Roth.Restart.Harmonics
