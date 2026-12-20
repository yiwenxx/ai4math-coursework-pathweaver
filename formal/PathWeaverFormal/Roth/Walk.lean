import PathWeaverFormal.Roth.Riesz

/-! A base measure with a bounded number of independent additive steps.
The same operator is used to bound the product and to cover the set. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m : Nat} [NeZero n] {W V S : Part n}

def reach (V : Part n) : Nat → G n → Prop
  | 0,t => t=0
  | m+1,t => ∃ z ∈ V, ∃ u, reach V m u ∧ t=u+z

def walk (W V : Part n) : Nat → (G n → C) → C
  | 0,f => W.complex f
  | m+1,f => V.complex (fun z => walk W V m (fun x => f (x+z)))

namespace walk

omit [NeZero n] in
theorem complex_add (V : Part n) (f g : G n → C) :
    V.complex (fun x => f x+g x)=V.complex f+V.complex g := by
  unfold Part.complex
  rw [sm.add,Semiring.left_distrib]

omit [NeZero n] in
theorem add (W V : Part n) (m : Nat) (f g : G n → C) :
    walk W V m (fun x => f x+g x)=walk W V m f+walk W V m g := by
  induction m generalizing f g with
  | zero => rw [walk,walk,walk,complex_add]
  | succ m ih =>
    simp only [walk,ih (fun x => f (x+_)) (fun x => g (x+_)),complex_add]

omit [NeZero n] in
theorem left (W V : Part n) (m : Nat) (a : C) (f : G n → C) :
    walk W V m (fun x => a*f x)=a*walk W V m f := by
  induction m generalizing f with
  | zero => rw [walk,walk,Part.complex_left]
  | succ m ih =>
    simp only [walk,ih,Part.complex_left]

theorem cover {f : G n → C} (p : ∀ x, 0≤(f x).re)
    (sub : ∀ t, reach V m t → ∀ x ∈ S, x-t ∈ W) :
    sm S.xs (fun x => (f x).re) ≤ W.size*(walk W V m f).re := by
  suffices l : ∀ u : G n, (∀ t, reach V m t → ∀ x ∈ S, x-(t+u) ∈ W) →
      sm S.xs (fun x => (f x).re) ≤ W.size*(walk W V m (fun x => f (x+u))).re by
    simpa only [Semiring.add_zero] using l 0 (by simpa only [Semiring.add_zero])
  clear sub
  induction m with
  | zero =>
    intro u h
    let E := W.image (fun x => x+u) (by intro i j e;grind only)
    have s : S ⊆ E := by
      intro x hx
      exact Part.in_image.mpr ⟨x-(0+u),h 0 (by rw [reach]) x hx,by grind only⟩
    have le := sm.contained s S.nd E.nd (f:=fun x => (f x).re) (fun i _ => p i)
    rw [walk,Part.complex_re,Part.mean,← sm.map W.xs (fun x => x+u) (fun x => (f x).re)]
    exact le
  | succ m ih =>
    intro u h
    rw [walk,Part.complex_re,← Part.avg_mul]
    apply Part.avg_lo
    intro z hz
    have c := ih (z+u) (by
      intro t ht x hx
      rw [← Semiring.add_assoc]
      exact h (t+z) ⟨z,hz,t,ht,rfl⟩ x hx)
    simpa only [Semiring.add_assoc] using c

end walk
namespace Primitive
variable (r : Primitive n)

theorem walk_char (W V : Part n) (m : Nat) (k : G n) :
    walk W V m (r.char k)=r.coeff W k*r.coeff V k^m := by
  induction m with
  | zero => rw [walk,Semiring.pow_zero,Semiring.mul_one];rfl
  | succ m ih =>
    have e (z : G n) : walk W V m (fun x => r.char k (x+z)) =
        r.char k z*(r.coeff W k*r.coeff V k^m) := by
      simp only [show ∀ x, r.char k (x+z)=r.char k z*r.char k x by
        intro x;rw [r.add,CommRing.mul_comm],walk.left,ih]
    rw [walk]
    simp only [e,Part.complex_right]
    unfold coeff
    rw [Semiring.pow_succ]
    grind only

def tone (W V S : Part n) (m : Nat) (xs : List (G n)) (k : G n) :=
  walk W V m (fun x => r.char k x*C.ofR (r.riesz S xs x))

theorem tone_nil (W V S : Part n) (m : Nat) (k : G n) :
    r.tone W V S m [] k=r.coeff W k*r.coeff V k^m := by
  simp only [tone,riesz,pr.nil,C.ofR_one,Semiring.mul_one,r.walk_char]

omit [NeZero n] in
private theorem wave_series (S : Part n) (i x : G n) :
    C.ofR (1+r.wave S i x) = 1+
      C.ofR (1/8)*(r.coeff S i).conj*r.char i x+
      C.ofR (1/8)*r.coeff S i*(r.char i x).conj := by
  unfold wave
  apply C.ext <;> simp only [C.re_add,C.im_add,C.re_ofR,C.im_ofR,C.re_one,C.im_one,
    C.re_mul,C.im_mul,C.re_conj,C.im_conj] <;> grind only

theorem expand_tone (W V S : Part n) (m : Nat) (xs : List (G n)) (i k : G n) :
    r.tone W V S m (i::xs) k = r.tone W V S m xs k +
      C.ofR (1/8)*(r.coeff S i).conj*r.tone W V S m xs (k+i)+
      C.ofR (1/8)*r.coeff S i*r.tone W V S m xs (k-i) := by
  have e (x : G n) :
      r.char k x*C.ofR (r.riesz S (i::xs) x) =
      r.char k x*C.ofR (r.riesz S xs x)+
      C.ofR (1/8)*(r.coeff S i).conj*(r.char (k+i) x*C.ofR (r.riesz S xs x))+
      C.ofR (1/8)*r.coeff S i*(r.char (k-i) x*C.ofR (r.riesz S xs x)) := by
    rw [show r.riesz S (i::xs) x = (1+r.wave S i x)*r.riesz S xs x from rfl,
      C.ofR_mul,r.wave_series,r.key_add,r.key_sub]
    grind only
  unfold tone
  simp only [e,walk.add,walk.left]

private theorem tone_bound (W V S : Part n) (m : Nat) (xs : List (G n)) (i k : G n) :
    (r.tone W V S m (i::xs) k).mag ≤ (r.tone W V S m xs k).mag +
    1/8*(r.tone W V S m xs (k+i)).mag+1/8*(r.tone W V S m xs (k-i)).mag := by
  rw [r.expand_tone]
  apply le_trans (C.triangle _ _)
  have l := C.triangle (r.tone W V S m xs k)
    (C.ofR (1/8)*(r.coeff S i).conj*r.tone W V S m xs (k+i))
  have c (a : G n) := R.mulR (r.coeff_le S i) (C.mag_nonneg (r.tone W V S m xs a))
  have u := c (k+i)
  have v := c (k-i)
  simp only [C.mag_mul,C.mag_ofR (by grind only : (0:Real)≤1/8),C.mag_conj] at l ⊢
  grind only

/-- All signed translates of k by this list avoid the auxiliary spectrum. -/
def Away (V : Part n) : List (G n) → G n → Prop
  | [],k => ¬r.Spec V 2 k
  | i::xs,k => Away V xs k ∧ Away V xs (k+i) ∧ Away V xs (k-i)

def Independent (V : Part n) : List (G n) → Prop
  | [] => True
  | i::xs => Independent V xs ∧ r.Away V xs i ∧ r.Away V xs (-i)

variable {xs : List (G n)} {k : G n}

theorem tail (W S : Part n) (m : Nat) (a : r.Away V xs k) :
    dy m*(r.tone W V S m xs k).mag ≤ dy xs.length := by
  induction xs generalizing k with
  | nil =>
    rw [Away,Spec] at a
    rw [r.tone_nil,C.mag_mul,C.mag_pow,List.length_nil,dy.zero]
    have t := R.pow_le (R.mul0 (by grind only : (0:Real)≤2) (C.mag_nonneg (r.coeff V k)))
      (show 2*(r.coeff V k).mag≤1 by grind only) m
    rw [CommSemiring.mul_pow,one_pow] at t
    have h := R.mulL (R.mulR (r.coeff_le W k) (R.pow0 (C.mag_nonneg (r.coeff V k)) m)) (dy.nn m)
    unfold dy at *
    grind only
  | cons i xs ih =>
    rw [Away] at a
    have f := ih a.1
    have g := ih a.2.1
    have h := ih a.2.2
    have := R.mulL (r.tone_bound W V S m xs i k) (dy.nn m)
    have := dy.nn xs.length
    rw [List.length_cons,dy.add,dy.one]
    grind only

theorem independent_bound (W S : Part n) (m : Nat) (a : r.Independent V xs) :
    dy m*(r.tone W V S m xs 0).mag ≤ dy m+dy xs.length := by
  induction xs with
  | nil =>
    rw [r.tone_nil,r.coeff_zero,r.coeff_zero,one_pow,Semiring.one_mul,C.mag_one,
      List.length_nil,dy.zero]
    grind only
  | cons i xs ih =>
    rw [Independent] at a
    have f := ih a.1
    have g := r.tail W S m a.2.1
    have h := r.tail W S m a.2.2
    have u := R.mulL (r.tone_bound W V S m xs i 0) (dy.nn m)
    rw [AddCommMonoid.zero_add,show (0:G n)-i= -i by grind only] at u
    have := dy.nn xs.length
    rw [List.length_cons,dy.add,dy.one]
    grind only

theorem riesz_upper (a : r.Independent V xs)
    (sub : ∀ t, reach V xs.length t → ∀ x ∈ S, x-t ∈ W) :
    S.size*S.avg (r.riesz S xs) ≤ W.size*2 := by
  have b : (r.tone W V S xs.length xs 0).mag≤2 := by
    apply R.cancelL (dy.pos xs.length)
    have := r.independent_bound W S xs.length a
    grind only
  have e := le_trans (C.re_le _) b
  simp only [tone,r.trivial,Semiring.one_mul] at e
  have h := walk.cover (f:=fun x => C.ofR (r.riesz S xs x))
    (by simp only [C.re_ofR];exact r.riesz0 _ _) sub
  rw [S.mean]
  exact le_trans h (R.mulL e W.s0)

#print axioms riesz_upper
end Primitive
end
end PathWeaverFormal.Roth
