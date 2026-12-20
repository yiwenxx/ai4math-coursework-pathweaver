import PathWeaverFormal.Roth.Primitive
import PathWeaverFormal.Roth.Part

/-! Cyclic characters and counting-measure Fourier coefficients. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {α : Type} {n : Nat}

namespace sm
theorem re (xs : List α) (f : α → C) :
    (sm xs f).re=sm xs (fun i => (f i).re) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons,C.re_add,ih,cons]

theorem ofR (xs : List α) (f : α → Real) :
    C.ofR (sm xs f)=sm xs (fun i => C.ofR (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons,C.ofR_add,ih,cons]

theorem conj (xs : List α) (f : α → C) :
    (sm xs f).conj=sm xs (fun i => (f i).conj) := by
  induction xs with
  | nil => exact C.conj_ofR 0
  | cons x xs ih => rw [cons,C.conj_add,ih,cons]

theorem mag (xs : List α) (f : α → C) :
    (sm xs f).mag≤sm xs (fun i => (f i).mag) := by
  induction xs with
  | nil => exact le_of_eq C.mag_zero
  | cons x xs ih =>
    rw [cons,cons]
    apply le_trans (C.triangle _ _)
    grind only
end sm

namespace Part
def complex (X : Part n) (f : G n → C) := C.ofR X.wt*sm X.xs f

theorem complex_sm (X : Part n) (ys : List α) (f : G n → α → C) :
    X.complex (fun x => sm ys (f x))=sm ys (fun i => X.complex (fun x => f x i)) := by
  unfold complex
  rw [sm.swap,sm.mul]

theorem complex_ofR (X : Part n) (f : G n → Real) :
    X.complex (fun x => C.ofR (f x))=C.ofR (X.avg f) := by
  rw [complex,avg,C.ofR_mul,sm.ofR]

theorem complex_eq {X : Part n} {f g : G n → C} (h : ∀ x ∈ X, f x=g x) :
    X.complex f=X.complex g := congrArg (C.ofR X.wt*·) (sm.eq h)

theorem complex_left (X : Part n) (a : C) (f : G n → C) :
    X.complex (fun x => a*f x)=a*X.complex f := by
  unfold complex;rw [sm.mul];grind only

theorem complex_right (X : Part n) (f : G n → C) (a : C) :
    X.complex (fun x => f x*a)=X.complex f*a := by
  unfold complex;rw [sm.right,Semiring.mul_assoc]

theorem complex_conj (X : Part n) (f : G n → C) :
    X.complex (fun x => (f x).conj)=(X.complex f).conj := by
  unfold complex;rw [C.conj_mul,C.conj_ofR,sm.conj]

theorem complex_re (X : Part n) (f : G n → C) :
    (X.complex f).re=X.avg (fun x => (f x).re) := by
  rw [complex,avg,C.re_mul,C.re_ofR,C.im_ofR,sm.re]
  grind only

theorem complex_mag (X : Part n) (f : G n → C) :
    (X.complex f).mag≤X.avg (fun x => (f x).mag) := by
  rw [complex,avg,C.mag_mul,C.mag_ofR X.w0]
  exact R.mulL (sm.mag _ _) X.w0

theorem complex_const (X : Part n) (z : C) : X.complex (fun _ => z)=z := by
  rw [complex,sm.const,← Semiring.mul_assoc]
  change C.ofR X.wt * C.ofR X.size*z=z
  rw [← C.ofR_mul,X.ws,C.ofR_one,Semiring.one_mul]

theorem complex_sub (X : Part n) (f g : G n → C) :
    X.complex (fun x => f x-g x)=X.complex f-X.complex g := by
  unfold complex;rw [sm.sub];grind only

theorem c_integral (X : Part n) (f : G n → C) :
    whole (fun x => C.ofR (X.mu x)*f x)=X.complex f := by
  unfold complex
  rw [← X.sum_indicator f,← sm.mul]
  apply sm.eq
  intro i _
  by_cases h : i ∈ X
  · rw [mem_mu h,ite_eq_left h]
  · rw [out_mu h,ite_eq_right h,C.ofR_zero,Semiring.mul_zero,Semiring.zero_mul]
end Part

namespace Primitive
variable [NeZero n] (r : Primitive n)

def char (a x : G n) : C := r.z^(a*x).val

omit [NeZero n] in
theorem symm (a x : G n) : r.char a x=r.char x a := by
  unfold char
  rw [Fin.mul_comm]

@[simp] theorem at_zero (a : G n) : r.char a 0=1 := by
  rw [char,Semiring.mul_zero,Fin.val_zero,Semiring.pow_zero]

@[simp] theorem trivial (x : G n) : r.char 0 x=1 := by
  rw [r.symm,r.at_zero]

omit [NeZero n] in
theorem mag (a x : G n) : (r.char a x).mag=1 := by
  rw [char,C.mag_pow,r.unit,one_pow]

theorem add (a x y : G n) : r.char a (x+y)=r.char a x*r.char a y := by
  unfold char
  rw [Semiring.left_distrib,Fin.val_add,← reduce r.period,Semiring.pow_add]

theorem neg (a x : G n) : r.char a (-x)=(r.char a x).conj := by
  have k := C.unitarity (r.mag a x)
  have t : r.char a x*r.char a (-x)=1 := by
    rw [← r.add,show x+ -x=0 by grind only,r.at_zero]
  calc
    _ = (r.char a x*(r.char a x).conj)*r.char a (-x) := by rw [k,Semiring.one_mul]
    _ = (r.char a x*r.char a (-x))*(r.char a x).conj := by grind only
    _ = _ := by rw [t,Semiring.one_mul]

theorem sub (a x y : G n) : r.char a (x-y)=r.char a x*(r.char a y).conj := by
  rw [Ring.sub_eq_add_neg,r.add,r.neg]

theorem key_add (x y t : G n) : r.char (x+y) t=r.char x t*r.char y t := by
  rw [r.symm,r.add,r.symm t x,r.symm t y]
theorem key_sub (x y t : G n) : r.char (x-y) t=r.char x t*(r.char y t).conj := by
  rw [r.symm,r.sub,r.symm t x,r.symm t y]
theorem key_neg (x t : G n) : r.char (-x) t=(r.char x t).conj := by
  rw [r.symm,r.neg,r.symm t x]

theorem faithful {a : G n} (e : r.char a 1=1) : a=0 := by
  rw [char,Semiring.mul_one] at e
  have h := Nat.mod_eq_zero_of_dvd (r.order _ e)
  rw [Nat.mod_eq_of_lt a.isLt] at h
  exact Fin.ext h

theorem orthogonal {a : G n} (h : a≠0) : whole (r.char a)=0 := by
  have e := sm.shift 1 (r.char a)
  simp only [r.add,whole,sm.right] at e
  apply C.mul_eq_zero (x := r.char a 1-1)
  · grind only
  · intro q
    exact h (r.faithful (by grind only))

theorem delta (x : G n) :
    whole (fun a => r.char a x)=if x=0 then C.ofR (n:Real) else 0 := by
  by_cases h : x=0
  · subst x
    simp only [at_zero,whole,sm.const,space,List.length_finRange,Semiring.mul_one,ite_true]
    rfl
  · rw [ite_eq_right h]
    exact (sm.eq (fun a _ => r.symm a x)).trans (r.orthogonal h)

def coeff (X : Part n) (a : G n) := X.complex (r.char a)
omit [NeZero n] in
theorem coeff_le (X : Part n) (a : G n) : (r.coeff X a).mag≤1 := by
  apply le_trans (X.complex_mag (r.char a))
  exact Part.avg_hi (fun _ _ => le_of_eq (r.mag _ _))

theorem coeff_zero (X : Part n) : r.coeff X 0=1 := by
  unfold coeff
  rw [← X.complex_const 1]
  exact Part.complex_eq (fun _ _ => r.trivial _)

theorem coeff_neg (X : Part n) (a : G n) : r.coeff X (-a)=(r.coeff X a).conj := by
  unfold coeff
  rw [← Part.complex_conj]
  exact Part.complex_eq (fun _ _ => r.key_neg _ _)

end Primitive
end
end PathWeaverFormal.Roth
