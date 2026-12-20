import PathWeaverFormal.Roth.Fourier

/-!
Spectrum splitting. Thresholds are parameterized by their reciprocal,
which is also the parameter used to bound the number of new frequencies.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
namespace Primitive
variable {n q u h : Nat} [NeZero n] (r : Primitive n)
  {A B X Y Z V W T : Part n} {t : G n} {M a d : Real}

def Spec (X : Part n) (d : Real) (k : G n) :=
  1≤d*(r.coeff X k).mag

def mask (X : Part n) (d : Real) (f : G n → Real) (k : G n) :=
  if r.Spec X d k then f k else 0

def mass (A B X : Part n) (d : Real) :=
  whole (r.mask X d (r.weight A B))

def scale (X : Part n) (f : G n → Real) (k : G n) := f k * (r.coeff X k).mag

def pair (A B X Y : Part n) := r.scale X (r.scale Y (r.weight A B))

omit [NeZero n] in
theorem scale_nonneg (X : Part n) {f : G n → Real} (p : ∀ k, 0≤f k) (k : G n) :
    0≤r.scale X f k := R.mul0 (p _) (C.mag_nonneg _)

omit [NeZero n] in
theorem scale_le (X : Part n) {f : G n → Real} (p : ∀ k, 0≤f k) (k : G n) :
    r.scale X f k≤f k := by
  have h := R.mulL (r.coeff_le X k) (p k)
  rw [Semiring.mul_one] at h
  exact h

omit [NeZero n] in
theorem mask_nonneg (X : Part n) {f : G n → Real} (p : ∀ k, 0≤f k) (k : G n) :
    0≤r.mask X d f k := by
  unfold mask
  split
  · exact p _
  · exact le_refl _

omit [NeZero n] in
theorem mask_le (X : Part n) {f : G n → Real} (p : ∀ k, 0≤f k) (k : G n) :
    r.mask X d f k≤f k := by
  unfold mask
  split
  · exact le_refl _
  · exact p _

omit [NeZero n] in
theorem remove (X : Part n) {f : G n → Real} (p : ∀ k, 0≤f k) (pd : 0≤d) :
    d*whole (r.scale X f)≤d*whole (r.mask X d f)+whole f := by
  unfold whole
  rw [← sm.mul,← sm.mul,← sm.add]
  apply sm.le
  intro k _
  have nn := p k
  unfold mask
  split
  · have := R.mulL (r.scale_le X p k) pd
    grind only
  · rename_i out
    unfold Spec at out
    have h := R.mulL (by grind only : d*(r.coeff X k).mag≤1) nn
    unfold scale
    grind only

theorem pair_le (A B X Y : Part n) :
    2*whole (r.pair A B X Y)≤energy A B X+energy A B Y := by
  rw [r.energy_series A B X,r.energy_series A B Y]
  unfold whole
  rw [← sm.mul,← sm.add]
  apply sm.le
  intro k _
  have h := R.mul0 (r.weight0 A B k) (R.sq ((r.coeff X k).mag-(r.coeff Y k).mag))
  rw [← C.sq_mag,← C.sq_mag]
  unfold pair scale
  grind only

theorem shifted_le (A B X Y Z : Part n) (t : G n) :
    shifted A B X Y Z t≤whole (r.scale Z (r.pair A B X Y)) := by
  have e := C.re_le (C.ofR (shifted A B X Y Z t))
  rw [C.re_ofR,r.shift_series] at e
  apply le_trans (le_trans e (sm.mag _ _))
  apply sm.le
  intro k _
  simp only [C.mag_mul,C.mag_ofR (r.weight0 A B k),C.mag_conj,r.mag,pair,scale]
  exact le_of_eq (by grind only)

theorem mask_pair (A B X Y Z : Part n) (d : Real) :
    whole (r.mask Z d (r.pair A B X Y))≤r.mass A B Z d := by
  apply sm.le
  intro k _
  unfold mask
  split
  · exact le_trans (r.scale_le _ (r.scale_nonneg _ (r.weight0 _ _)) _)
      (r.scale_le _ (r.weight0 _ _) _)
  · exact le_refl _

theorem second (A B X Y Z : Part n) (e : Real) (pd : 0≤d) :
    d*whole (r.mask Z e (r.pair A B X Y))≤d*r.mass A B X d+r.mass A B Z e := by
  let f := r.mask Z e (r.weight A B)
  have nf : ∀ k, 0≤f k := r.mask_nonneg _ (r.weight0 _ _)
  have a : whole (r.mask Z e (r.pair A B X Y))≤whole (r.scale X f) := by
    apply sm.le
    intro k _
    unfold scale f mask
    split
    · exact R.mulR (r.scale_le Y (r.weight0 _ _) k) (C.mag_nonneg _)
    · rw [Semiring.zero_mul];exact le_refl _
  have l : whole (r.mask X d f) ≤ r.mass A B X d := by
    apply sm.le
    intro k _
    unfold mask
    split
    · exact r.mask_le Z (r.weight0 _ _) k
    · exact le_refl _
  have s := le_trans (R.mulL a pd) (r.remove X nf pd)
  have z := R.mulL l pd
  change d*_ ≤ d*_+whole f
  grind only

private theorem deduct {p w s : Real} (pp : 0<p) (pm : 0≤M) (pa : 1≤dy 32*a)
    (cut : dy 42*p*w≤dy 42*p*s+p*M) : w≤s+1/1024*(a*M) := by
  have de : dy 42 = 1024*dy 32 := by
    rw [show 42=10+32 by decide,dy.add]
    have h : dy 10=1024 := by unfold dy;grind only
    rw [h]
  have r := R.mulL (R.mulR pa pm) (le_of_lt pp)
  apply R.cancelL (R.mulP (dy.pos 42) pp)
  rw [de] at cut ⊢
  grind only

theorem mask_weight (A B Z : Part n) (d : Real) :
    0≤r.mass A B Z d := by
  apply sm.nonneg
  exact fun k _ => r.mask_nonneg Z (r.weight0 A B) k

theorem concentrate (s : Smoothed A B W V T q u h M a X Y Z t)
    (pm : 0≤M) (pa : 1≤dy 32*a) :
    1020/1024*(a*M)≤whole (r.mask Z (dy 42*dy h) (r.pair A B X Y)) := by
  have he := r.pair_le A B X Y
  have on : whole (r.pair A B X Y)≤dy h*M := by
    have := s.ex; have := s.ey; grind only
  have p := R.mul0 (dy.nn 42) (dy.nn h)
  have e := r.remove Z (r.scale_nonneg X (r.scale_nonneg Y (r.weight0 A B))) p
  have w := R.mulL (le_trans s.lower (r.shifted_le A B X Y Z t)) p
  have c : dy 42 * dy h * (1021/1024*(a*M)) ≤
      dy 42 * dy h * whole (r.mask Z (dy 42*dy h) (r.pair A B X Y))+dy h*M := by
    unfold pair at on w ⊢
    grind only
  have := deduct (dy.pos h) pm pa c
  grind only

theorem split_mass (s : Smoothed A B W V T q u h M a X Y Z t)
    (pm : 0≤M) (pa : 1≤dy 32*a) (pq : 0<q) :
    (q:Real)*M ≤ r.mass A B Z (dy 42*dy h) ∨
    1019/1024*(a*M) ≤ r.mass A B X (dy 42*q) := by
  have g := r.concentrate s pm pa
  by_cases z : (q:Real)*M ≤ r.mass A B Z (dy 42*dy h)
  · exact .inl z
  have p := R.mul0 (dy.nn 42) (R.nat0 q)
  have k := r.second A B X Y Z (dy 42*dy h) p
  have w := R.mulL g p
  have c : dy 42 * (q:Real) * (1020/1024*(a*M)) ≤
      dy 42 * (q:Real) * r.mass A B X (dy 42*q) + (q:Real)*M := by grind only
  have := deduct (R.natP pq) pm pa c
  exact .inr (by grind only)

end Primitive
end
end PathWeaverFormal.Roth
