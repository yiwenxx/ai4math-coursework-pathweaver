import PathWeaverFormal.Roth.Complex

/-!
Exact characters of a cyclic group of order 3^k. At every stage pick a
cube root on the same half circle and verify its order arithmetically.
This gives odd orders within a factor three of any requested length.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
noncomputable section

structure Primitive (n : Nat) where
  z : C
  unit : z.mag=1
  upper : 0≤z.im
  period : z^n=1
  order : ∀ j : Nat, z^j=1 → n ∣ j

namespace Primitive
variable {x y z : C} {n m : Nat}

theorem reduce (p : z^n=1) (j : Nat) : z^j=z^(j%n) := by
  conv => lhs;rw [← Nat.mod_add_div j n,Semiring.pow_add,pow_mul,p,one_pow,Semiring.mul_one]

theorem same_upper (u : x.mag=1) (v : y.mag=1)
    (p : 0≤x.im) (q : 0≤y.im) (e : x.re=y.re) : x=y := by
  have h := C.sq_mag x
  have l := C.sq_mag y
  rw [u,Semiring.mul_one] at h
  rw [v,Semiring.mul_one] at l
  unfold C.norm at h l
  exact C.ext e (R.of_sq p q (by grind only))

private theorem cube (z : C) :
    (z^(3:Nat)).re=z.re*z.re*z.re-3*z.re*(z.im*z.im) ∧
    (z^(3:Nat)).im=z.im*(3*(z.re*z.re)-z.im*z.im) := by
  rw [Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_one]
  simp only [C.re_mul,C.im_mul]
  grind only

theorem third (u : y.mag=1) (p : 0≤y.im) :
    ∃ x : C, x.mag=1 ∧ 0≤x.im ∧ x^(3:Nat)=y := by
  have a := C.re_le y
  have b := C.neg_re_le y
  obtain ⟨r,l,h,e⟩ := Real.third (by grind only : -2≤2*y.re) (by grind only)
  let t := r/2
  have lo : 1/2≤t := by unfold t;grind only
  have hi : t≤1 := by unfold t;grind only
  have room : 0≤1-t*t := by
    have := R.mulR hi (by grind only : 0≤t)
    grind only
  have small : 1≤4*(t*t) := by
    have := R.mono lo lo (by grind only) (by grind only)
    grind only
  let x : C := ⟨t,Real.sqrt (1-t*t)⟩
  have eq : x.im*x.im=1-x.re*x.re := Real.sqrt_sq room
  have nn : 0≤x.im := Real.sqrt_nonneg _
  have ux : x.mag=1 := C.norm_unit (by unfold C.norm;grind only)
  have re : x.re=r/2 := rfl
  refine ⟨x,ux,nn,same_upper ?_ u ?_ p ?_⟩
  · rw [C.mag_pow,ux,one_pow]
  · rw [(cube x).2]
    change 1≤4*(x.re*x.re) at small
    exact R.mul0 nn (by grind only)
  · rw [(cube x).1,eq,re]
    grind only

theorem order_three (cube1 : z^(3:Nat)=1) (ne : z≠1) (j : Nat)
    (h : z^j=1) : 3∣j := by
  rw [reduce cube1] at h
  have : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases this with e|e|e
  · exact Nat.dvd_of_mod_eq_zero e
  · rw [e,Semiring.pow_one] at h;contradiction
  · rw [e] at h
    rw [show (3:Nat)=2+1 by decide,Semiring.pow_succ,h,Semiring.one_mul] at cube1
    contradiction

private theorem initial : Nonempty (Primitive 3) := by
  let z : C := ⟨-1/2,Real.sqrt (3/4)⟩
  have e : z.re= -1/2 := rfl
  have sq : z.im*z.im=3/4 := Real.sqrt_sq (by grind only)
  have u := C.norm_unit (x := z) (by unfold C.norm;grind only)
  have cube1 : z^(3:Nat)=1 := by
    apply C.ext
    · rw [(cube z).1,C.re_one]
      grind only
    · rw [(cube z).2,C.im_one]
      grind only
  have ne : z≠1 := by
    intro h
    rw [h,C.re_one] at e
    grind only
  exact ⟨⟨z,u,Real.sqrt_nonneg _,cube1,order_three cube1 ne⟩⟩

theorem next (r : Primitive n) (div : 3∣n) (pos : 0<n) :
    Nonempty (Primitive (n*3)) := by
  obtain ⟨x,u,p,eq⟩ := third r.unit r.upper
  have per : x^(n*3)=1 := by rw [Nat.mul_comm,pow_mul,eq,r.period]
  have ne : x^n≠1 := by
    obtain ⟨k,t⟩ := div
    intro h
    rw [t,pow_mul,eq] at h
    have low := Nat.le_of_dvd (by omega : 0<k) (r.order _ h)
    omega
  refine ⟨⟨x,u,p,per,fun j h => ?_⟩⟩
  have old : r.z^j=1 := by rw [← eq,← pow_mul,Nat.mul_comm,pow_mul,h,one_pow]
  obtain ⟨k,e⟩ := r.order _ old
  rw [e,pow_mul] at h
  rw [e]
  exact Nat.mul_dvd_mul_left _ (order_three (by rw [← pow_mul];exact per) ne _ h)

theorem exists_root (k : Nat) : Nonempty (Primitive (3^(k+1))) := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    obtain ⟨r⟩ := ih
    rw [Nat.pow_succ]
    exact next r (by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _) (Nat.pow_pos (by decide))

#print axioms exists_root
end Primitive
end
end PathWeaverFormal.Roth
