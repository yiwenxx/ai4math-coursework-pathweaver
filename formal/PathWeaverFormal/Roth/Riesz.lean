import PathWeaverFormal.Roth.Product
import PathWeaverFormal.Roth.Spectrum

/-!
Discrete lower bound on a Riesz product, with no choice of arguments.
Each multiplier uses the conjugate of the coefficient itself. Its
variance cost is then of order the squared modulus, as is its gain.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
namespace Primitive
variable {n d H : Nat} (r : Primitive n) {S : Part n}
  {xs : List (G n)} {k : G n}

def wave (S : Part n) (k x : G n) :=
  1/4*((r.coeff S k).conj*r.char k x).re

def riesz (S : Part n) (xs : List (G n)) (x : G n) :=
  pr xs (fun k => 1+r.wave S k x)

def block (d : Nat) := 8*d^2

def limit (H d : Nat) := block d*(H+3)

private theorem wave_mean (S : Part n) (k : G n) :
    S.avg (r.wave S k)=1/4*(r.coeff S k).norm := by
  unfold wave
  rw [Part.avg_mul,← Part.complex_re,Part.complex_left]
  change 1/4*((r.coeff S k).conj*r.coeff S k).re=_
  rw [CommRing.mul_comm _ (r.coeff S k),C.mul_conj,C.re_ofR]

theorem wave_bound (S : Part n) (k x : G n) :
    0≤1+r.wave S k x ∧ 0≤1-r.wave S k x ∧
    r.wave S k x*r.wave S k x≤1/16*(r.coeff S k).norm := by
  let u := (r.coeff S k).conj*r.char k x
  have e : u.mag=(r.coeff S k).mag := by
    unfold u;rw [C.mag_mul,C.mag_conj,r.mag,Semiring.mul_one]
  have h := r.coeff_le S k
  have a := C.re_le u
  have b := C.neg_re_le u
  have l := R.mul0 (show 0≤u.mag-u.re by grind only) (show 0≤u.mag+u.re by grind only)
  change 0≤1+1/4*u.re ∧ 0≤1-1/4*u.re ∧ 1/4*u.re*(1/4*u.re)≤_
  rw [← C.sq_mag,← e]
  grind only

theorem riesz0 (S : Part n) (xs : List (G n)) (x : G n) : 0≤r.riesz S xs x :=
  pr.nonneg (fun k _ => (r.wave_bound S k x).1)

private theorem block_pos (pd : 0<d) : 0<block d :=
  Nat.mul_pos (by decide) (Nat.pow_pos pd)

private theorem norm_le (S : Part n) (k : G n) : (r.coeff S k).norm≤1 := by
  rw [← C.sq_mag]
  have le := r.coeff_le S k
  exact le_trans (R.mono le le (C.mag_nonneg _) (by grind only)) (by grind only)

private theorem norm_lb (pd : 0<d) (h : r.Spec S d k) :
    (block d:Real)⁻¹ ≤ 1/8*(r.coeff S k).norm := by
  have l := R.pow_le (by grind only : (0:Real)≤1) h 2
  rw [one_pow,CommSemiring.mul_pow] at l
  have pb := R.natP (block_pos pd)
  apply R.cancelL pb
  rw [Field.mul_inv_cancel (Ne.symm (ne_of_lt pb)),← C.sq_mag,block,
    Semiring.natCast_mul,R.cast_pow]
  change 1≤8*(d:Real)^2*_
  grind only

private theorem single_gain (pd : 0<d) (h : r.Spec S d k) :
    (1+(block d:Real)⁻¹)^S.xs.length ≤ pr S.xs (fun x => 1+r.wave S k x) := by
  let t := (block d:Real)⁻¹
  let z := 1-1/4*(r.coeff S k).norm
  have nz := r.norm_le S k
  have pz : 0<z := by unfold z;grind only
  have pt : 0<t := R.invP (R.natP (block_pos pd))
  have le : t≤1/8*(r.coeff S k).norm := r.norm_lb pd h
  have s : sm S.xs (fun x => 1-r.wave S k x) = S.size*z := by
    rw [← S.mean,Part.avg_sub,Part.avg_const,r.wave_mean]
  have a := pr.amgm (le_of_lt pz) (xs:=S.xs) (f:=fun x => 1-r.wave S k x)
    (fun x _ => (r.wave_bound S k x).2.1) (le_of_eq s)
  have low : ((1+t)*z)^S.xs.length ≤ pr S.xs (fun x =>
      (1+r.wave S k x)*(1-r.wave S k x)) := by
    rw [← pr.const]
    refine pr.le (fun _ _ => R.mul0 (by grind only) (le_of_lt pz)) ?_
    intro x _
    have b := (r.wave_bound S k x).2.2
    have := R.mul0 (le_of_lt pt) (show 0≤(r.coeff S k).norm by grind only)
    unfold z
    grind only
  rw [pr.mul,CommSemiring.mul_pow] at low
  exact R.cancelR (R.powP pz _) (le_trans low
    (R.mulL a (pr.nonneg (fun x _ => (r.wave_bound S k x).1))))

private theorem product_gain (pd : 0<d) (h : ∀ k ∈ xs, r.Spec S d k) :
    ((1+(block d:Real)⁻¹)^xs.length)^S.xs.length ≤ pr S.xs (r.riesz S xs) := by
  induction xs with
  | nil =>
    change ((1+(block d:Real)⁻¹)^0)^S.xs.length ≤ pr S.xs (fun _ => 1)
    rw [pr.const,Semiring.pow_zero];exact le_refl _
  | cons k xs ih =>
    have g := r.single_gain pd (h k (by simp))
    have l := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have p := R.invP (R.natP (block_pos pd))
    rw [List.length_cons,Semiring.pow_succ,CommRing.mul_comm _ (1+_),CommSemiring.mul_pow]
    have e : r.riesz S (k::xs)=fun x => (1+r.wave S k x)*r.riesz S xs x := rfl
    rw [e,pr.mul]
    exact R.mono g l (R.pow0 (by grind only) _)
      (pr.nonneg (fun _ _ => r.riesz0 _ _ _))

theorem riesz_lower (pd : 0<d) (l : xs.length=limit H d) (h : ∀ k ∈ xs, r.Spec S d k) :
    dy (H+3)≤S.avg (r.riesz S xs) := by
  have p := R.natP (block_pos pd)
  have le := dy.bernoulli (le_of_lt (R.invP p)) (block d)
  rw [Field.mul_inv_cancel (Ne.symm (ne_of_lt p))] at le
  have enough : dy (H+3)≤(1+(block d:Real)⁻¹)^xs.length := by
    rw [l,limit,pow_mul]
    exact R.pow_le (by grind only : (0:Real)≤2) (by grind only) _
  apply le_trans enough
  have nn : 0≤S.avg (r.riesz S xs) := Part.avg_lo (fun _ _ => r.riesz0 _ _ _)
  apply R.of_pow nn S.pos
  exact le_trans (r.product_gain pd h) (pr.amgm nn
    (fun _ _ => r.riesz0 _ _ _) (le_of_eq (S.mean _).symm))

#print axioms riesz_lower
end Primitive
end
end PathWeaverFormal.Roth
