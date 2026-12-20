import PathWeaverFormal.Roth.Restart.Fourier

/-! A common spectrum keeps the two testing factors. This matters when the previous frequencies are discarded. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n j : Nat} [NeZero n] (r : Primitive n)
  {S P : Source n} {A B X Y Z D : Part n} {t : G n} {M a : Real}

def bits (j : Nat) := cut j+(10+j)+3
def freq (j : Nat) := 2^bits j

def pair (S : Source n) (B X Y : Part n) := r.scale X (r.scale Y (weight r S B))

theorem pair_le (A : Source n) (B X Y : Part n) :
    2*whole (pair r A B X Y)≤energy A B X+energy A B Y := by
  rw [energy_series r A B X,energy_series r A B Y]
  unfold whole
  rw [← sm.mul,← sm.add]
  apply sm.le
  intro k _
  have h := R.mul0 (weight0 r A B k) (R.sq ((r.coeff X k).mag-(r.coeff Y k).mag))
  rw [← C.sq_mag,← C.sq_mag]
  unfold pair Primitive.scale
  grind only

theorem shifted_le (A : Source n) (B X Y Z : Part n) (t : G n) :
    shifted A B X Y Z t≤whole (r.scale Z (pair r A B X Y)) := by
  have e := C.re_le (C.ofR (shifted A B X Y Z t))
  rw [C.re_ofR,shift_series r] at e
  apply le_trans (le_trans e (sm.mag _ _))
  apply sm.le
  intro k _
  simp only [C.mag_mul,C.mag_ofR (weight0 r A B k),C.mag_conj,r.mag,pair,Primitive.scale]
  exact le_of_eq (by grind only)

private theorem offset (pm : 0≤M) (pa : 1≤dy (cut j)*a) :
    2*M≤dy (bits j)*(eps j*(a*M)) := by
  have h := R.mulR pa pm
  have e : dy 3=8 := by unfold dy;grind only
  rw [bits,dy.add,dy.add,e,
    show dy (cut j)*dy (10+j)*8*(eps j*(a*M))=
      8*(dy (10+j)*eps j)*(dy (cut j)*a*M) by grind only,cancel]
  grind only

theorem concentrate (pm : 0≤M) (pa : 1≤dy (cut j)*a)
    (ex : energy S B X≤2*M) (ey : energy S B Y≤2*M)
    (low : (1-3*eps j)*(a*M)≤shifted S B X Y Z t) :
    (1-4*eps j)*(a*M) ≤ whole (r.mask Z (freq j) (pair r S B X Y)) := by
  rw [freq,dy.cast]
  have le := pair_le r S B X Y
  have cost : whole (pair r S B X Y)≤dy (bits j)*(eps j*(a*M)) :=
    le_trans (by grind only : whole (pair r S B X Y)≤2*M) (offset pm pa)
  have g := r.remove Z (r.scale_nonneg X (r.scale_nonneg Y (weight0 r S B))) (dy.nn (bits j))
  have f := R.mulL (le_trans low (shifted_le r S B X Y Z t)) (dy.nn (bits j))
  apply R.cancelL (dy.pos (bits j))
  unfold pair at *
  grind only

def StillAt (Z : Part n) (j : Nat) (D : Part n) (d : Real) :=
  ∀ t ∈ D, ∀ k, r.Spec Z d k → r.gap k t≤eps j

def Still (Z : Part n) (j : Nat) (D : Part n) := StillAt r Z j D (freq j)

omit [NeZero n] in
theorem quietAt {d : Real} (h : StillAt r Z j D d) (k) (e : r.Spec Z d k) :
    1-2*eps j≤(r.coeff D k).norm := by
  have u : (r.coeff D k-1).mag≤eps j := by
    have le := D.complex_mag (fun x => r.char k x-1)
    rw [Part.complex_sub,D.complex_const] at le
    exact le_trans le (Part.avg_hi (fun x hx => h x hx _ e))
  have v := C.dist_add (1:C) (r.coeff D k) 0
  rw [C.dist_flip 1 (r.coeff D k),show (1:C)-0=1 by grind only,
    show r.coeff D k-0=r.coeff D k by grind only,C.mag_one] at v
  have l : 1-eps j≤(r.coeff D k).mag := by grind only
  have := small j
  have s := R.mono l l (by grind only) (C.mag_nonneg _)
  rw [C.sq_mag] at s
  have := R.sq (eps j)
  grind only

theorem transmitAt {d : Real} (h : StillAt r Z j D d) (dom : Dominated r A B S) (eq : P.mu=smooth A D)
    (X Y : Part n) :
    2*((1-2*eps j)*whole (r.mask Z d (pair r S B X Y))) ≤
    energy P B X + energy P B Y := by
  apply le_trans _ (pair_le r P B X Y)
  apply R.mulL _ (by grind only)
  unfold whole
  rw [← sm.mul]
  apply sm.le
  intro k _
  unfold Primitive.mask
  split
  · rename_i e
    have v : (1-2*eps j)*weight r S B k≤weight r P B k := by
      rw [multiply r eq]
      have := small j
      rw [CommRing.mul_comm (r.weight A B k)]
      exact R.mono (quietAt r h k e) (dom k) (by grind only) (r.weight0 _ _ _)
    unfold pair Primitive.scale
    rw [← Semiring.mul_assoc,← Semiring.mul_assoc]
    exact R.mulR (R.mulR v (C.mag_nonneg _)) (C.mag_nonneg _)
  · rw [Semiring.mul_zero]
    exact r.scale_nonneg _ (r.scale_nonneg _ (weight0 r _ _)) _

omit [NeZero n] in
theorem quiet (h : Still r Z j D) (k) (e : r.Spec Z (freq j) k) :
    1-2*eps j≤(r.coeff D k).norm := quietAt r h k e

theorem transmit (h : Still r Z j D) (dom : Dominated r A B S) (eq : P.mu=smooth A D)
    (X Y : Part n) :
    2*((1-2*eps j)*whole (r.mask Z (freq j) (pair r S B X Y))) ≤
    energy P B X + energy P B Y :=
  transmitAt r h dom eq X Y

theorem transfer (h : Still r Z j D) (dom : Dominated r A B S) (eq : P.mu=smooth A D)
    (pm : 0≤M) (aa : 0≤a) (pa : 1≤dy (cut j)*a)
    (ex : energy S B X≤2*M) (ey : energy S B Y≤2*M)
    (low : (1-3*eps j)*(a*M)≤shifted S B X Y Z t) :
    (1-6*eps j)*(a*M)≤energy P B X ∨ (1-6*eps j)*(a*M)≤energy P B Y := by
  have e := concentrate r pm pa ex ey low
  have := small j
  have s := R.mulL e (by grind only : 0≤1-2*eps j)
  have m := R.mul0 (R.sq (eps j)) (R.mul0 aa pm)
  have w := transmit r h dom eq X Y
  grind only
end
end PathWeaverFormal.Roth.Restart
