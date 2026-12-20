import PathWeaverFormal.Roth.Character
import PathWeaverFormal.Roth.Incidence
import PathWeaverFormal.Roth.Smoothing

/-!
Exact inversion for the nonnegative Fourier weights of the
autocorrelation. Every average is with respect to a probability measure.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
namespace Primitive
variable {n : Nat} [NeZero n] (r : Primitive n)

def weight (A B : Part n) (k : G n) : Real :=
  (B.size/(n:Real)) * (r.coeff A k).norm

theorem weight0 (A B : Part n) (k : G n) : 0≤r.weight A B k := by
  unfold weight
  rw [← C.sq_mag]
  exact R.mul0 (R.div0 B.s0 (R.natP (Nat.zero_lt_of_ne_zero (NeZero.ne n)))) (R.sq _)

private theorem expand (A : Part n) (k d : G n) :
    C.ofR (r.coeff A k).norm*r.char k d =
      whole (fun x => whole (fun y =>
        C.ofR (A.mu x*A.mu y)*r.char k (d+(y-x)))) := by
  rw [← C.mul_conj,CommRing.mul_comm (r.coeff A k),coeff,← Part.c_integral]
  unfold whole
  rw [sm.conj,sm.product,← sm.right]
  apply sm.eq
  intro x _
  rw [← sm.right]
  apply sm.eq
  intro y _
  rw [C.conj_mul,C.conj_ofR,r.add,r.sub,C.ofR_mul]
  grind only

private theorem recover (A : Part n) (d x : G n) :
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

theorem raw (A : Part n) (d : G n) :
    whole (fun k => C.ofR (r.coeff A k).norm*r.char k d) =
      C.ofR (corr A.mu d)*C.ofR (n:Real) := by
  simp only [r.expand]
  unfold corr whole
  rw [sm.swap]
  rw [sm.ofR,← sm.right]
  apply sm.eq
  intro x _
  rw [sm.swap]
  exact r.recover A d x

theorem inversion (A B : Part n) (d : G n) :
    C.ofR (F A B d) = whole (fun k => C.ofR (r.weight A B k)*r.char k d) := by
  have e : (n:Real)≠0 := Ne.symm (ne_of_lt (R.natP (Nat.zero_lt_of_ne_zero (NeZero.ne n))))
  have z := r.raw A d
  unfold whole at z ⊢
  simp only [weight,C.ofR_mul,Semiring.mul_assoc,sm.mul,z]
  rw [show C.ofR (B.size/(n:Real))*(C.ofR (corr A.mu d)*C.ofR (n:Real))=
    C.ofR (B.size/(n:Real))*C.ofR (n:Real)*C.ofR (corr A.mu d) by grind only,
    ← C.ofR_mul,Field.div_mul_cancel e]
  exact C.ofR_mul _ _

theorem corr_coeff (X Y : Part n) (k : G n) :
    X.complex (fun x => Y.complex (fun y => r.char k (x-y))) =
    r.coeff X k * (r.coeff Y k).conj := by
  simp only [r.sub,Part.complex_left,Part.complex_conj,Part.complex_right,coeff]

theorem cross_series (A B X Y : Part n) :
    C.ofR (cross A B X Y) = whole (fun k =>
      C.ofR (r.weight A B k)*(r.coeff X k*(r.coeff Y k).conj)) := by
  unfold cross
  simp only [← Part.complex_ofR,r.inversion,whole,Part.complex_sm,Part.complex_left,
    r.corr_coeff]

theorem energy_series (A B X : Part n) :
    energy A B X=whole (fun k => r.weight A B k*(r.coeff X k).norm) := by
  have h := r.cross_series A B X X
  simp only [C.mul_conj,← C.ofR_mul,whole,← sm.ofR] at h
  exact congrArg C.re h

theorem shift_series (A B X Y Z : Part n) (t : G n) :
    C.ofR (shifted A B X Y Z t) = whole (fun k =>
      C.ofR (r.weight A B k)*
        ((r.coeff X k*(r.coeff Y k).conj)*(r.coeff Z k*(r.char k t).conj))) := by
  unfold shifted
  simp only [← Part.complex_ofR,r.inversion,whole,Part.complex_sm,Part.complex_left,
    r.add,Part.complex_right,r.sub,Part.complex_conj,coeff]

#print axioms inversion
#print axioms energy_series
#print axioms shift_series
end Primitive
end
end PathWeaverFormal.Roth
