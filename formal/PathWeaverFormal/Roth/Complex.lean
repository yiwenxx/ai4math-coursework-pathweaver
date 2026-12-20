import PathWeaverFormal.Roth.Numbers

/-!
Complex scalars and their modulus. We only use the commutative ring,
so division of Fourier sums is always by a real scalar.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

structure C where
  re : Real
  im : Real

namespace C
def ofR (x : Real) : C := ⟨x,0⟩

theorem ext {x y : C} (r : x.re=y.re) (i : x.im=y.im) : x=y := by
  cases x;cases y;simp_all

private def p (x y : C) : C :=
  ⟨x.re*y.re-x.im*y.im,x.re*y.im+x.im*y.re⟩
private def power (x : C) : Nat → C
  | 0 => ofR 1
  | n+1 => p (power x n) x

instance : CommRing C where
  add x y := ⟨x.re+y.re,x.im+y.im⟩
  neg x := ⟨-x.re,-x.im⟩
  sub x y := ⟨x.re-y.re,x.im-y.im⟩
  mul := p
  ofNat n := ⟨ofR (OfNat.ofNat n)⟩
  natCast := ⟨fun n => ofR n⟩
  intCast := ⟨fun n => ofR n⟩
  nsmul := ⟨fun n x => p (ofR n) x⟩
  zsmul := ⟨fun n x => p (ofR n) x⟩
  npow := ⟨power⟩
  add_zero x := ext (Semiring.add_zero _) (Semiring.add_zero _)
  add_comm x y := ext (Semiring.add_comm _ _) (Semiring.add_comm _ _)
  add_assoc x y z := ext (Semiring.add_assoc _ _ _) (Semiring.add_assoc _ _ _)
  mul_comm x y := by change p x y=p y x;apply ext <;> dsimp [p] <;> grind only
  mul_assoc x y z := by change p (p x y) z=p x (p y z);apply ext <;> dsimp [p] <;> grind only
  mul_one x := by change p x (ofR 1)=x;apply ext <;> dsimp [p,ofR] <;> grind only
  one_mul x := by change p (ofR 1) x=x;apply ext <;> dsimp [p,ofR] <;> grind only
  mul_zero x := by change p x (ofR 0)=ofR 0;apply ext <;> dsimp [p,ofR] <;> grind only
  zero_mul x := by change p (ofR 0) x=ofR 0;apply ext <;> dsimp [p,ofR] <;> grind only
  left_distrib x y z := by
    change p x ⟨y.re+z.re,y.im+z.im⟩ =
      ⟨(p x y).re+(p x z).re,(p x y).im+(p x z).im⟩
    apply ext <;> dsimp [p] <;> grind only
  right_distrib x y z := by
    change p ⟨x.re+y.re,x.im+y.im⟩ z =
      ⟨(p x z).re+(p y z).re,(p x z).im+(p y z).im⟩
    apply ext <;> dsimp [p] <;> grind only
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel x := ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg x y := ext (Ring.sub_eq_add_neg _ _) (Ring.sub_eq_add_neg _ _)
  ofNat_succ n := ext (Semiring.ofNat_succ n) (Semiring.add_zero 0).symm
  ofNat_eq_natCast n := congrArg ofR (Semiring.ofNat_eq_natCast _)
  nsmul_eq_natCast_mul _ _ := rfl
  neg_zsmul n x := by
    change p (ofR ((-n:Int):Real)) x =
      ⟨-(p (ofR n) x).re,-(p (ofR n) x).im⟩
    apply ext <;> dsimp [p,ofR] <;> rw [Ring.intCast_neg] <;> grind only
  zsmul_natCast_eq_nsmul n x := by
    change p (ofR ((n:Int):Real)) x=p (ofR n) x
    rw [Ring.intCast_natCast]
  intCast_ofNat n := congrArg ofR (Ring.intCast_ofNat n)
  intCast_neg n := ext (Ring.intCast_neg n) AddCommGroup.neg_zero.symm

@[simp] theorem re_ofR (x : Real) : (ofR x).re=x := rfl
@[simp] theorem im_ofR (x : Real) : (ofR x).im=0 := rfl
@[simp] theorem re_zero : (0:C).re=0 := rfl
@[simp] theorem im_zero : (0:C).im=0 := rfl
@[simp] theorem re_one : (1:C).re=1 := rfl
@[simp] theorem im_one : (1:C).im=0 := rfl
@[simp] theorem re_add (x y : C) : (x+y).re=x.re+y.re := rfl
@[simp] theorem im_add (x y : C) : (x+y).im=x.im+y.im := rfl
@[simp] theorem re_sub (x y : C) : (x-y).re=x.re-y.re := rfl
@[simp] theorem im_sub (x y : C) : (x-y).im=x.im-y.im := rfl
@[simp] theorem re_neg (x : C) : (-x).re= -x.re := rfl
@[simp] theorem im_neg (x : C) : (-x).im= -x.im := rfl
@[simp] theorem re_mul (x y : C) : (x*y).re=x.re*y.re-x.im*y.im := rfl
@[simp] theorem im_mul (x y : C) : (x*y).im=x.re*y.im+x.im*y.re := rfl

theorem ofR_zero : ofR 0=0 := rfl
theorem ofR_one : ofR 1=1 := rfl
theorem ofR_add (x y : Real) : ofR (x+y)=ofR x+ofR y :=
  ext rfl (Semiring.add_zero 0).symm
theorem ofR_neg (x : Real) : ofR (-x)= -ofR x := ext rfl AddCommGroup.neg_zero.symm
theorem ofR_sub (x y : Real) : ofR (x-y)=ofR x-ofR y := by
  rw [Ring.sub_eq_add_neg,ofR_add,ofR_neg,Ring.sub_eq_add_neg]

theorem ofR_mul (x y : Real) : ofR (x*y)=ofR x*ofR y := by
  apply ext <;> simp only [re_mul,im_mul,re_ofR,im_ofR] <;> grind only

theorem ofR_pow (x : Real) (n : Nat) : ofR (x^n)=(ofR x)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero];rfl
  | succ n ih => rw [Semiring.pow_succ,ofR_mul,ih,Semiring.pow_succ]

def conj (x : C) : C := ⟨x.re,-x.im⟩
def norm (x : C) := x.re*x.re+x.im*x.im
def mag (x : C) := Real.sqrt x.norm
@[simp] theorem re_conj (x : C) : x.conj.re=x.re := rfl
@[simp] theorem im_conj (x : C) : x.conj.im= -x.im := rfl
@[simp] theorem conj_conj (x : C) : x.conj.conj=x := by apply ext <;> simp <;> grind only

theorem conj_ofR (x : Real) : (ofR x).conj=ofR x := ext rfl AddCommGroup.neg_zero
theorem conj_add (x y : C) : (x+y).conj=x.conj+y.conj := by
  apply ext <;> simp <;> grind only
theorem conj_sub (x y : C) : (x-y).conj=x.conj-y.conj := by
  apply ext <;> simp <;> grind only
theorem conj_mul (x y : C) : (x*y).conj=x.conj*y.conj := by
  apply ext <;> simp <;> grind only

theorem sq_mag (x : C) : x.mag*x.mag=x.norm :=
  Real.sqrt_sq (by unfold norm;have := R.sq x.re;have := R.sq x.im;grind only)
theorem mag_nonneg (x : C) : 0≤x.mag := Real.sqrt_nonneg _

theorem norm_mul (x y : C) : (x*y).norm=x.norm*y.norm := by
  simp only [norm,re_mul,im_mul]
  grind only
theorem mul_conj (x : C) : x*x.conj=ofR x.norm := by
  apply ext <;> simp [norm] <;> grind only

theorem mag_mul (x y : C) : (x*y).mag=x.mag*y.mag := by
  apply R.of_sq (mag_nonneg _) (R.mul0 (mag_nonneg _) (mag_nonneg _))
  rw [sq_mag,norm_mul,← sq_mag x,← sq_mag y]
  grind only

theorem mag_conj (x : C) : x.conj.mag=x.mag := by
  apply R.of_sq (mag_nonneg _) (mag_nonneg _)
  rw [sq_mag,sq_mag]
  simp [norm]
  grind only

theorem re_le (x : C) : x.re≤x.mag := by
  apply R.le_sq (mag_nonneg _)
  rw [sq_mag]
  unfold norm
  have := R.sq x.im
  grind only

theorem im_le (x : C) : x.im≤x.mag := by
  apply R.le_sq (mag_nonneg _)
  rw [sq_mag]
  unfold norm
  have := R.sq x.re
  grind only

theorem mag_neg (x : C) : (-x).mag=x.mag := by
  apply R.of_sq (mag_nonneg _) (mag_nonneg _)
  rw [sq_mag,sq_mag]
  simp [norm]
  grind only

theorem neg_re_le (x : C) : -x.re≤x.mag := by
  have h := re_le (-x)
  rw [mag_neg,re_neg] at h
  exact h

theorem neg_im_le (x : C) : -x.im≤x.mag := by
  have h := im_le (-x)
  rw [mag_neg,im_neg] at h
  exact h

theorem mag_ofR {x : Real} (p : 0≤x) : (ofR x).mag=x := by
  apply R.of_sq (mag_nonneg _) p
  rw [sq_mag]
  simp [norm]
  grind only

@[simp] theorem mag_one : (1:C).mag=1 := mag_ofR (by grind only)
@[simp] theorem mag_zero : (0:C).mag=0 := mag_ofR (le_refl _)

theorem mag_eq_zero {x : C} (h : x.mag=0) : x=0 := by
  have := re_le x
  have := im_le x
  have := neg_re_le x
  have := neg_im_le x
  apply ext <;> simp only [re_zero,im_zero] <;> grind only

theorem mag_pos {x : C} (h : x≠0) : 0<x.mag :=
  lt_of_le_of_ne (mag_nonneg _) (fun e => h (mag_eq_zero e.symm))

theorem mul_eq_zero {x y : C} (h : x*y=0) (hx : x≠0) : y=0 := by
  have e := congrArg mag h
  rw [mag_mul,mag_zero] at e
  apply mag_eq_zero
  have p := mag_pos hx
  have := mag_nonneg y
  by_cases t : 0<y.mag
  · have := R.mulP p t;grind only
  · grind only

theorem triangle (x y : C) : (x+y).mag≤x.mag+y.mag := by
  have l := re_le (x*y.conj)
  rw [re_mul,mag_mul,mag_conj,re_conj,im_conj] at l
  have := mag_nonneg x
  have := mag_nonneg y
  apply R.le_sq (by grind only)
  have a := sq_mag x
  have b := sq_mag y
  rw [sq_mag]
  simp only [norm,re_add,im_add] at a b ⊢
  grind only

theorem mag_pow (x : C) (n : Nat) : (x^n).mag=x.mag^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero,mag_one]
  | succ n ih => rw [Semiring.pow_succ,mag_mul,ih,Semiring.pow_succ]

theorem dist_add (x y z : C) : (x-z).mag ≤ (x-y).mag + (y-z).mag := by
  rw [show x-z=(x-y)+(y-z) by grind only]
  exact triangle _ _

theorem dist_mul {x y : C} (p : x.mag=1) :
    (x*y-1).mag≤(x-1).mag+(y-1).mag := by
  have t := dist_add (x*y) x 1
  rw [show x*y-x=x*(y-1) by grind only,mag_mul,p,Semiring.one_mul] at t
  rw [Semiring.add_comm]
  exact t

theorem dist_flip (x y : C) : (x-y).mag=(y-x).mag := by
  rw [show x-y= -(y-x) by grind only,mag_neg]

theorem unitarity {x : C} (p : x.mag=1) : x*x.conj=1 := by
  rw [mul_conj,← sq_mag,p,Semiring.mul_one];rfl

theorem norm_unit {x : C} (p : x.norm=1) : x.mag=1 := by
  apply R.of_sq (mag_nonneg _) (by grind only)
  rw [sq_mag,p,Semiring.mul_one]

end C
end
end PathWeaverFormal.Roth
