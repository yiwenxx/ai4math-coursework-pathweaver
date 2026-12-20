import PathWeaverFormal.Roth.Restart.Parameters

/-! Positive tensor powers and comparison of centered and uncentered samples. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n : Nat} {ι : Type} {X Y : Part n}

def mean (X Y : Part n) (f : G n → G n → Real) := X.avg (fun x => Y.avg (f x))
theorem mean_add (X Y : Part n) (f g : G n → G n → Real) :
    mean X Y (fun x y => f x y+g x y)=mean X Y f+mean X Y g := by
  simp only [mean,Part.avg_add]
theorem mean_mul (X Y : Part n) (c : Real) (f : G n → G n → Real) :
    mean X Y (fun x y => c*f x y)=c*mean X Y f := by
  simp only [mean,Part.avg_mul]
theorem mean_le {f g : G n → G n → Real} (h : ∀ x ∈ X, ∀ y ∈ Y, f x y≤g x y) :
    mean X Y f≤mean X Y g :=
  Part.avg_le (fun x hx => Part.avg_le (h x hx))

def form (is : List ι) (a b : G n → ι → Real) (X Y : Part n) (f g : G n → Real) (v : Nat) :=
  mean X Y (fun x y => f x*g y*gram is a b x y^v)

theorem next (is : List ι) (a b : G n → ι → Real) (X Y : Part n) (f g : G n → Real) (v : Nat) :
    form is a b X Y f g (v+1)=
      sm is (fun i => form is a b X Y (fun x => f x*a x i) (fun y => g y*b y i) v) := by
  have h (x y : G n) :
      f x*g y*gram is a b x y^(v+1)=
      sm is (fun i => f x*a x i*(g y*b y i)*gram is a b x y^v) := by
    rw [Semiring.pow_succ,← Semiring.mul_assoc]
    let c := f x*g y*gram is a b x y^v
    change c*sm is (fun i => a x i*b y i)=_
    rw [← sm.mul]
    apply sm.eq
    intro i _
    unfold c;grind only
  simp only [form,mean,h,Part.avg_sm]

theorem zero (is : List ι) (a b : G n → ι → Real) (X Y : Part n) (f g : G n → Real) :
    form is a b X Y f g 0=X.avg f*Y.avg g := by
  simp only [form,mean,Semiring.pow_zero,Semiring.mul_one,Part.avg_mul,Part.avg_right]

theorem positive (is : List ι) (a : G n → ι → Real) (X : Part n) (f : G n → Real) (v : Nat) :
    0≤form is a a X X f f v := by
  induction v generalizing f with
  | zero => rw [zero];exact R.sq _
  | succ v ih =>
    rw [next]
    exact sm.nonneg (fun _ _ => ih _)

theorem amgm (is : List ι) (a b : G n → ι → Real) (X Y : Part n) (f g : G n → Real) (v : Nat) :
    2*form is a b X Y f g v≤form is a a X X f f v + form is b b Y Y g g v := by
  induction v generalizing f g with
  | zero =>
    rw [zero,zero,zero]
    have := R.sq (X.avg f-Y.avg g)
    grind only
  | succ v ih =>
    rw [next,next,next,← sm.mul,← sm.add]
    exact sm.le (fun _ _ => ih _ _)

theorem powers (is : List ι) (a : G n → ι → Real) (X : Part n) (v : Nat) :
    0≤mean X X (fun x y => gram is a a x y^v) := by
  simpa only [form,Semiring.one_mul] using positive is a X (fun _ => 1) v

theorem compare (is : List ι) (a b : G n → ι → Real) (X Y : Part n) (v : Nat) (c : Real) :
    2*(c^v*mean X Y (fun x y => gram is a b x y^v)) ≤
      mean X X (fun x y => gram is a a x y^v) +
      (c*c)^v * mean Y Y (fun x y => gram is b b x y^v) := by
  have h := amgm is a b X Y (fun _ => 1) (fun _ => c^v) v
  simpa only [form,Semiring.one_mul,mean_mul,CommSemiring.mul_pow] using h

end
end PathWeaverFormal.Roth.Restart.Cluster
