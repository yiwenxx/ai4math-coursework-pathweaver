import PathWeaverFormal.Roth.Sums

/-!
A Gram comparison for the initial high moment. Adjoining a constant
coordinate and changing the sign of the second vector handles the
balanced function directly, including the shift in the convolution.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
noncomputable section
variable {α β κ : Type} {n : Nat}

def gram (ks : List κ) (a : α → κ → Real) (b : β → κ → Real)
    (x : α) (y : β) := sm ks (fun t => a x t*b y t)

private def form (ks : List κ) (a : α → κ → Real) (b : β → κ → Real)
    (xs : List α) (ys : List β) (f : α → Real) (g : β → Real) (v : Nat) :=
  sm xs (fun x => sm ys (fun y => f x*g y*(gram ks a b x y)^v))

private theorem step (ks : List κ) (a : α → κ → Real) (b : β → κ → Real)
    (xs : List α) (ys : List β) (f : α → Real) (g : β → Real) (v : Nat) :
    form ks a b xs ys f g (v+1) =
      sm ks (fun t => form ks a b xs ys (fun x => f x*a x t) (fun y => g y*b y t) v) := by
  unfold form
  rw [sm.swap ks xs]
  apply sm.eq
  intro x _
  rw [sm.swap ks ys]
  apply sm.eq
  intro y _
  rw [Semiring.pow_succ,← Semiring.mul_assoc]
  let c := f x*g y*(gram ks a b x y)^v
  change c*sm ks (fun t => a x t*b y t)=_
  rw [← sm.mul]
  apply sm.eq
  intro t _
  unfold c
  grind only

private theorem initial (ks : List κ) (a : α → κ → Real) (b : β → κ → Real)
    (xs : List α) (ys : List β) (f : α → Real) (g : β → Real) :
    form ks a b xs ys f g 0 = sm xs f * sm ys g := by
  unfold form
  simp only [Semiring.pow_zero,Semiring.mul_one,sm.mul,sm.right]

private theorem compare (ks : List κ) (a : α → κ → Real) (b : β → κ → Real)
    (xs : List α) (ys : List β) (f : α → Real) (g : β → Real) (v : Nat) :
    2*form ks a b xs ys f g v ≤ form ks a a xs xs f f v + form ks b b ys ys g g v := by
  induction v generalizing f g with
  | zero =>
    rw [initial,initial,initial]
    have := R.sq (sm xs f-sm ys g)
    grind only
  | succ v ih =>
    rw [step,step,step,← sm.mul,← sm.add]
    exact sm.le (fun _ _ => ih _ _)

theorem gram_le (ks : List κ) (a : α → κ → Real) (b : β → κ → Real)
    (xs : List α) (ys : List β) (v : Nat) :
    2*sm xs (fun x => sm ys (fun y => (gram ks a b x y)^v)) ≤
    sm xs (fun x => sm xs (fun y => (gram ks a a x y)^v)) +
    sm ys (fun x => sm ys (fun y => (gram ks b b x y)^v)) := by
  simpa only [form,Semiring.one_mul] using compare ks a b xs ys (fun _ => 1) (fun _ => 1) v

variable [NeZero n]

def conv (f g : G n → Real) (s : G n) := whole (fun x => f x*g (s-x))
def corr (f : G n → Real) (s : G n) := whole (fun x => f x*f (x-s))

namespace Gram
def coordinates (n : Nat) := none :: (space n).map some

def left (f : G n → Real) (c : Real) (x : G n) : Option (G n) → Real
  | none => 1
  | some i => Real.sqrt c * f (i+x)

def right (f : G n → Real) (c : Real) (t y : G n) : Option (G n) → Real
  | none => 1
  | some i => -Real.sqrt c * f (t-y-i)

theorem self_left (f : G n → Real) {c : Real} (p : 0≤c) (x y : G n) :
    gram (coordinates n) (left f c) (left f c) x y=1+c*corr f (x-y) := by
  unfold gram coordinates corr
  rw [sm.cons,sm.map]
  change 1*1+_ = _
  rw [Semiring.mul_one,← sm.shift x,← sm.mul]
  apply congrArg (1+·)
  apply sm.eq
  intro i _
  have h := Real.sqrt_sq p
  rw [show i+x-(x-y)=i+y by grind only]
  simp only [left]
  grind only

theorem self_right (f : G n → Real) {c : Real} (p : 0≤c) (t x y : G n) :
    gram (coordinates n) (right f c t) (right f c t) x y=1+c*corr f (x-y) := by
  unfold gram coordinates corr
  rw [sm.cons,sm.map]
  change 1*1+_ = _
  rw [Semiring.mul_one,← sm.flip (t-y),← sm.mul]
  apply congrArg (1+·)
  apply sm.eq
  intro i _
  have h := Real.sqrt_sq p
  rw [show t-y-i-(x-y)=t-x-i by grind only]
  simp only [right]
  grind only

theorem cross (f : G n → Real) {c : Real} (p : 0≤c) (t x y : G n) :
    gram (coordinates n) (left f c) (right f c t) x y=1-c*conv f f (t+(x-y)) := by
  unfold gram coordinates conv
  rw [sm.cons,sm.map]
  change 1*1+_ = _
  rw [Semiring.mul_one,← sm.shift x,Ring.sub_eq_add_neg,← Ring.neg_mul,← sm.mul]
  apply congrArg (1+·)
  apply sm.eq
  intro i _
  have h := Real.sqrt_sq p
  rw [show t+(x-y)-(i+x)=t-y-i by grind only]
  simp only [left,right]
  grind only

theorem moment (W : List (G n)) (f : G n → Real) {c : Real} (p : 0≤c)
    (t : G n) (v : Nat) :
    sm W (fun x => sm W (fun y => (1-c*conv f f (t+(x-y)))^v)) ≤
      sm W (fun x => sm W (fun y => (1+c*corr f (x-y))^v)) := by
  have h := gram_le (coordinates n) (left f c) (right f c t) W W v
  simp only [cross f p,self_left f p,self_right f p] at h
  grind only

#print axioms moment
end Gram
end
end PathWeaverFormal.Roth
