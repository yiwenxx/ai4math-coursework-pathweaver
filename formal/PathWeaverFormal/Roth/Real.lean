import PathWeaverFormal.Roth.Cauchy
import PathWeaverFormal.KummerAlgebra

/-!
An ordered field obtained from the rational sequences. This is kept
local to the Roth proof and uses no analytic library.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
noncomputable section

def Real := Quotient (inferInstance : Setoid Seq)

namespace Real
def lim (x : Seq) : Real := Quotient.mk _ x
def rat (a : Rat) := lim (Seq.const a)

theorem same {x y : Seq} (h : ∀ i, x.val i=y.val i) : lim x=lim y :=
  Quotient.sound (Seq.same h)

private def sum : Real → Real → Real :=
  Quotient.lift₂ (fun x y => lim (x.add y))
    (fun _ _ _ _ h g => Quotient.sound (Seq.Equiv.add h g))
private def prod : Real → Real → Real :=
  Quotient.lift₂ (fun x y => lim (x.mul y))
    (fun _ _ _ _ h g => Quotient.sound (Seq.Equiv.mul h g))
private def minus : Real → Real :=
  Quotient.lift (fun x => lim x.neg)
    (fun _ _ h => Quotient.sound (Seq.Equiv.neg h))
private def power (x : Real) : Nat → Real
  | 0 => rat 1
  | n+1 => prod (power x n) x

theorem surj (x : Real) : ∃ a, x=lim a :=
  Quotient.inductionOn x (fun a => ⟨a,rfl⟩)

private theorem sum_lim (x y : Seq) : sum (lim x) (lim y)=lim (x.add y) := rfl
private theorem prod_lim (x y : Seq) : prod (lim x) (lim y)=lim (x.mul y) := rfl
private theorem minus_lim (x : Seq) : minus (lim x)=lim x.neg := rfl

instance : CommRing Real where
  add := sum
  neg := minus
  sub x y := sum x (minus y)
  mul := prod
  ofNat n := ⟨rat (OfNat.ofNat n)⟩
  natCast := ⟨fun n => rat n⟩
  intCast := ⟨fun n => rat n⟩
  nsmul := ⟨fun n x => prod (rat n) x⟩
  zsmul := ⟨fun n x => prod (rat n) x⟩
  npow := ⟨power⟩
  add_zero x := by
    obtain ⟨x,rfl⟩ := surj x
    exact same (x := x.add (Seq.const 0)) (fun i => Rat.add_zero _)
  add_comm x y := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    exact same (x := x.add y) (y := y.add x) (fun i => Rat.add_comm _ _)
  add_assoc x y z := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    exact same (x := (x.add y).add z) (y := x.add (y.add z)) (fun i => Rat.add_assoc _ _ _)
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    exact same (x := (x.mul y).mul z) (y := x.mul (y.mul z)) (fun i => Rat.mul_assoc _ _ _)
  mul_comm x y := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    exact same (x := x.mul y) (y := y.mul x) (fun i => Rat.mul_comm _ _)
  mul_one x := by
    obtain ⟨x,rfl⟩ := surj x
    exact same (x := x.mul (Seq.const 1)) (fun i => Rat.mul_one _)
  one_mul x := by
    obtain ⟨x,rfl⟩ := surj x
    exact same (x := (Seq.const 1).mul x) (fun i => Rat.one_mul _)
  mul_zero x := by
    obtain ⟨x,rfl⟩ := surj x
    exact same (x := x.mul (Seq.const 0)) (y := Seq.const 0) (fun i => Rat.mul_zero _)
  zero_mul x := by
    obtain ⟨x,rfl⟩ := surj x
    exact same (x := (Seq.const 0).mul x) (y := Seq.const 0) (fun i => Rat.zero_mul _)
  left_distrib x y z := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    exact same (x := x.mul (y.add z)) (y := (x.mul y).add (x.mul z))
      (fun i => Rat.mul_add _ _ _)
  right_distrib x y z := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    exact same (x := (x.add y).mul z) (y := (x.mul z).add (y.mul z))
      (fun i => Rat.add_mul _ _ _)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel x := by
    obtain ⟨x,rfl⟩ := surj x
    exact same (x := x.neg.add x) (y := Seq.const 0) (fun i => Rat.neg_add_cancel _)
  sub_eq_add_neg x y := rfl
  ofNat_succ n := by
    change rat (OfNat.ofNat (n+1)) = sum (rat (OfNat.ofNat n)) (rat 1)
    exact same (x := Seq.const (OfNat.ofNat (n+1)))
      (y := (Seq.const (OfNat.ofNat n)).add (Seq.const 1))
      (fun i => Semiring.ofNat_succ (α := Rat) n)
  ofNat_eq_natCast n := congrArg rat (Semiring.ofNat_eq_natCast n)
  nsmul_eq_natCast_mul _ _ := rfl
  neg_zsmul n x := by
    obtain ⟨x,rfl⟩ := surj x
    exact same (x := (Seq.const ((-n:Int) : Rat)).mul x)
      (y := ((Seq.const (n:Rat)).mul x).neg)
      (fun i => by simp only [Seq.mul,Seq.neg,Seq.const,Rat.intCast_neg,Rat.neg_mul])
  zsmul_natCast_eq_nsmul n x := by
    change prod (rat ((n:Int):Rat)) x=prod (rat n) x
    rw [Rat.intCast_natCast]
  intCast_ofNat n := congrArg rat (Ring.intCast_ofNat n)
  intCast_neg n := by
    exact same (x := Seq.const ((-n:Int):Rat)) (y := (Seq.const n).neg)
      (fun _ => Rat.intCast_neg n)

private def below : Real → Real → Prop :=
  Quotient.lift₂ Seq.Gap (fun _ _ _ _ h g => propext
    ⟨fun t => t.congr h g,fun t => t.congr (Seq.Equiv.symm h) (Seq.Equiv.symm g)⟩)

instance : LT Real := ⟨below⟩
instance : LE Real := ⟨fun x y => ¬below y x⟩

theorem lt_lim {x y : Seq} : lim x<lim y ↔ x.Gap y := Iff.rfl
theorem le_lim {x y : Seq} : lim x≤lim y ↔ ¬y.Gap x := Iff.rfl

instance : IsLinearOrder Real where
  le_refl x := by obtain ⟨x,rfl⟩ := surj x;exact (Seq.Equiv.refl x).not_gap
  le_total x y := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    by_cases h : y.Gap x
    · exact Or.inr h.asymm
    · exact Or.inl h
  le_antisymm x y := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    exact fun h g => Quotient.sound (Seq.equiv_of_no_gap g h)
  le_trans x y z := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    obtain ⟨z,rfl⟩ := surj z
    rw [le_lim,le_lim,le_lim]
    intro a b c
    by_cases h : x.Gap y
    · exact b (c.trans h)
    · exact b (c.congr (Seq.Equiv.refl _) (Seq.equiv_of_no_gap h a))

instance : LawfulOrderLT Real where
  lt_iff x y := by
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    rw [lt_lim,le_lim,le_lim]
    exact ⟨fun h => ⟨h.asymm,fun t => t h⟩,fun h => Classical.byContradiction h.2⟩

instance : OrderedRing Real where
  add_le_left_iff {a b} c := by
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    obtain ⟨z,rfl⟩ := surj c
    exact not_congr (Seq.Gap.add z).symm
  zero_lt_one := Seq.gap_const.mpr (by decide : (0:Rat)<1)
  mul_lt_mul_of_pos_right {a b c} h p := by
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    obtain ⟨z,rfl⟩ := surj c
    exact Seq.Gap.mul h p
  mul_lt_mul_of_pos_left {a b c} h p := by
    rw [CommRing.mul_comm c a,CommRing.mul_comm c b]
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    obtain ⟨z,rfl⟩ := surj c
    exact Seq.Gap.mul h p

private theorem reciprocal (x : Real) (p : x≠0) : ∃ y, x*y=1 := by
  obtain ⟨x,rfl⟩ := surj x
  obtain ⟨y,e⟩ := Seq.inverse x (fun h => p (Quotient.sound h))
  exact ⟨lim y,Quotient.sound (a := x.mul y) (b := Seq.const 1) e⟩

open Classical in
private def inverse (x : Real) : Real :=
  if p : x=0 then 0 else choose (reciprocal x p)

instance : Field Real :=
  KummerAlgebra.fieldOfInverse inverse
    (ne_of_lt (OrderedRing.zero_lt_one (R := Real)))
    (by simp [inverse]) (by
      intro x p
      rw [inverse,dite_eq_right p]
      exact Classical.choose_spec (reciprocal x p))

theorem rat_lt {a b : Rat} : rat a < rat b ↔ a < b := Seq.gap_const

theorem rat_le {a b : Rat} : rat a ≤ rat b ↔ a ≤ b := by
  change ¬ (rat b < rat a) ↔ _
  rw [rat_lt];grind only

theorem rat_add (a b : Rat) : rat (a+b) = rat a + rat b := rfl
theorem rat_mul (a b : Rat) : rat (a*b) = rat a * rat b := rfl
theorem rat_sub (a b : Rat) : rat (a-b) = rat a - rat b :=
  same (x := Seq.const (a-b)) (y := (Seq.const a).add (Seq.const b).neg)
    (fun _ => Rat.sub_eq_add_neg _ _)

theorem add_lim (x y : Seq) : lim x + lim y=lim (x.add y) := sum_lim _ _
theorem mul_lim (x y : Seq) : lim x * lim y=lim (x.mul y) := prod_lim _ _
theorem neg_lim (x : Seq) : -lim x=lim x.neg := minus_lim _

theorem le_of_eventual {x y : Seq} (h : Eventually (fun i => x.val i ≤ y.val i)) :
    lim x ≤ lim y := by
  rw [le_lim]
  rintro ⟨r,p,a⟩
  obtain ⟨i,l,u⟩ := (h.both a).some
  grind only

end Real
end
end PathWeaverFormal.Roth
