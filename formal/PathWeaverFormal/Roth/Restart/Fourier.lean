import PathWeaverFormal.Roth.Restart.Smoothing

/-! Exact Fourier series for the weighted measure. Smoothing attenuates each coefficient separately. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n : Nat} [NeZero n] (r : Primitive n)

def coef (A : Source n) (k : G n) := whole (fun x => C.ofR (A.mu x)*r.char k x)

def weight (A : Source n) (B : Part n) (k : G n) : Real :=
  (B.size/(n:Real)) * (coef r A k).norm

theorem weight0 (A : Source n) (B : Part n) (k : G n) : 0≤weight r A B k := by
  unfold weight
  rw [← C.sq_mag]
  exact R.mul0 (R.div0 B.s0 (R.natP (Nat.zero_lt_of_ne_zero (NeZero.ne n)))) (R.sq _)

private theorem expand (A : Source n) (k d : G n) :
    C.ofR (coef r A k).norm*r.char k d =
      whole (fun x => whole (fun y =>
        C.ofR (A.mu x*A.mu y)*r.char k (d+(y-x)))) := by
  rw [← C.mul_conj,CommRing.mul_comm (coef r A k),coef]
  unfold whole
  rw [sm.conj,sm.product,← sm.right]
  apply sm.eq
  intro x _
  rw [← sm.right]
  apply sm.eq
  intro y _
  rw [C.conj_mul,C.conj_ofR,r.add,r.sub,C.ofR_mul]
  grind only

private theorem recover (A : Source n) (d x : G n) :
    whole (fun y => whole (fun k => C.ofR (A.mu x*A.mu y)*r.char k (d+(y-x)))) =
      C.ofR (A.mu x*A.mu (x-d)) * C.ofR (n:Real) := by
  unfold whole
  simp only [sm.mul]
  rw [sm.single (List.nodup_finRange _) (List.mem_finRange (x-d))]
  · rw [show d+(x-d-x)=0 by grind only]
    have e := r.delta 0
    rw [ite_eq_left rfl] at e
    exact congrArg (_*·) e
  · intro y _ ne
    have miss : d+(y-x)≠0 := by grind only
    have e := r.delta (d+(y-x))
    rw [ite_eq_right miss] at e
    exact (congrArg (C.ofR (A.mu x*A.mu y)*·) e).trans (Semiring.mul_zero _)

theorem raw (A : Source n) (d : G n) :
    whole (fun k => C.ofR (coef r A k).norm*r.char k d) =
      C.ofR (corr A.mu d)*C.ofR (n:Real) := by
  simp only [expand r]
  unfold corr whole
  rw [sm.swap]
  rw [sm.ofR,← sm.right]
  apply sm.eq
  intro x _
  rw [sm.swap]
  exact recover r A d x

theorem inversion (A : Source n) (B : Part n) (d : G n) :
    C.ofR (F A B d) = whole (fun k => C.ofR (weight r A B k)*r.char k d) := by
  have e : (n:Real)≠0 := Ne.symm (ne_of_lt (R.natP (Nat.zero_lt_of_ne_zero (NeZero.ne n))))
  have z := raw r A d
  unfold whole at z ⊢
  simp only [weight,C.ofR_mul,Semiring.mul_assoc,sm.mul,z]
  rw [show C.ofR (B.size/(n:Real))*(C.ofR (corr A.mu d)*C.ofR (n:Real))=
    C.ofR (B.size/(n:Real))*C.ofR (n:Real)*C.ofR (corr A.mu d) by grind only,
    ← C.ofR_mul,Field.div_mul_cancel e]
  exact C.ofR_mul _ _

theorem cross_series (A : Source n) (B X Y : Part n) :
    C.ofR (cross A B X Y) = whole (fun k =>
      C.ofR (weight r A B k)*(r.coeff X k*(r.coeff Y k).conj)) := by
  unfold cross
  simp only [← Part.complex_ofR,inversion r,whole,Part.complex_sm,Part.complex_left,
    r.corr_coeff]

theorem energy_series (A : Source n) (B X : Part n) :
    energy A B X=whole (fun k => weight r A B k*(r.coeff X k).norm) := by
  have h := cross_series r A B X X
  simp only [C.mul_conj,← C.ofR_mul,whole,← sm.ofR] at h
  exact congrArg C.re h

theorem shift_series (A : Source n) (B X Y Z : Part n) (t : G n) :
    C.ofR (shifted A B X Y Z t) = whole (fun k =>
      C.ofR (weight r A B k)*
        ((r.coeff X k*(r.coeff Y k).conj)*(r.coeff Z k*(r.char k t).conj))) := by
  unfold shifted
  simp only [← Part.complex_ofR,inversion r,whole,Part.complex_sm,Part.complex_left,
    r.add,Part.complex_right,r.sub,Part.complex_conj,Primitive.coeff]

omit [NeZero n] in
theorem start (A B : Part n) (k : G n) : weight r (.start A) B k=r.weight A B k := by
  have h : coef r (.start A) k=r.coeff A k := A.c_integral _
  rw [weight,h];rfl

theorem attenuate {A D : Part n} {S : Source n} (eq : S.mu=smooth A D) (k : G n) :
    coef r S k = r.coeff A k*(r.coeff D k).conj := by
  unfold coef
  rw [eq]
  unfold smooth whole
  simp only [← Part.complex_ofR,← Part.complex_right]
  rw [← Part.complex_sm D (space n) (fun z t => C.ofR (A.mu (t+z))*r.char k t)]
  rw [Primitive.coeff,Primitive.coeff,← Part.complex_conj,← Part.complex_left]
  apply Part.complex_eq
  intro z _
  have m := sm.minus z (fun t => C.ofR (A.mu (t+z))*r.char k t)
  unfold whole at m
  rw [← m,← A.c_integral]
  unfold whole
  rw [← sm.right]
  apply sm.eq
  intro t _
  rw [show t-z+z=t by grind only,r.sub,Semiring.mul_assoc]

theorem multiply {A D : Part n} {S : Source n} (eq : S.mu=smooth A D) (B : Part n) (k : G n) :
    weight r S B k=r.weight A B k*(r.coeff D k).norm := by
  rw [weight,attenuate r eq,Primitive.weight,← C.sq_mag,← C.sq_mag,← C.sq_mag,
    C.mag_mul,C.mag_conj]
  grind only

def Dominated (A B : Part n) (S : Source n) := ∀ k, weight r S B k≤r.weight A B k

theorem decreases {A D : Part n} {S : Source n} (eq : S.mu=smooth A D) (B : Part n) :
    Dominated r A B S := by
  intro k
  rw [multiply r eq,← C.sq_mag]
  have l := r.coeff_le D k
  have u := R.mono l l (C.mag_nonneg _) (by grind only)
  have e := R.mulL u (r.weight0 A B k)
  rw [Semiring.one_mul,Semiring.mul_one] at e
  exact e
end
end PathWeaverFormal.Roth.Restart
