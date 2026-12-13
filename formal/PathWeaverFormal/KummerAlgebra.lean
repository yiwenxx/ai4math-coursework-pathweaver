import PathWeaverFormal.QuinticIterationEndToEnd

namespace PathWeaverFormal.KummerAlgebra

open Lean.Grind QuinticIterationEndToEnd
attribute [local instance] Semiring.natCast Ring.intCast

private def signedPower {A : Type} [CommRing A] (inv : A → A) (x : A) : Int → A
  | .ofNat n => x^n
  | .negSucc n => inv (x^(n+1))

/-- Equip an existing commutative ring with the given inverse algorithm. -/
@[instance_reducible] def fieldOfInverse {A : Type} [CommRing A] (inv : A → A) (nz : (0:A) ≠ 1)
    (iz : inv 0 = 0) (cancel : ∀ x : A, x ≠ 0 → x * inv x = 1) : Field A := by
  have i1 : inv 1 = 1 := by simpa only [Semiring.one_mul] using cancel 1 (Ne.symm nz)
  have twice (x : A) : inv (inv x) = x := by
    by_cases hx : x = 0
    · simp [hx, iz]
    have h := cancel x hx
    have hi : inv x ≠ 0 := by intro he; rw [he, Semiring.mul_zero] at h; exact nz h
    have h' := cancel _ hi
    calc
      inv (inv x) = (x * inv x) * inv (inv x) := by rw [h, Semiring.one_mul]
      _ = x := by rw [Semiring.mul_assoc, h', Semiring.mul_one]
  exact {
    toCommRing := inferInstance
    inv := inv
    div := fun x y => x * inv y
    zpow := ⟨signedPower inv⟩
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one := nz
    inv_zero := iz
    mul_inv_cancel := fun {x} => cancel x
    zpow_zero := fun x => Semiring.pow_zero x
    zpow_succ := fun x n => Semiring.pow_succ x n
    zpow_neg := by
      intro x n
      cases n with
      | ofNat n =>
        cases n with
        | zero => change x^(0:Nat) = inv (x^(0:Nat)); rw [Semiring.pow_zero, i1]
        | succ n => rfl
      | negSucc n => exact (twice (x^(n+1))).symm }

/-- Finite power-basis multiplication. The scalar field acts coefficientwise. -/
structure Product (k : Type) [Field k] (d : Nat) where
  mul : (Fin d → k) → (Fin d → k) → Fin d → k
  assoc : ∀ u v w, mul (mul u v) w = mul u (mul v w)
  comm : ∀ u v, mul u v = mul v u
  add : ∀ u v w, mul u (fun i => v i + w i) = fun i => mul u v i + mul u w i
  scalar : ∀ (a : k) v, mul (fun i => if i.val = 0 then a else 0) v = fun i => a * v i

structure Element {k : Type} [Field k] {d : Nat} (P : Product k d) where
  coeff : Fin d → k

namespace Element

variable {k : Type} [Field k] {d : Nat} {P : Product k d}

private theorem ext {x y : Element P} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; simp_all

def scalar (P : Product k d) (a : k) : Element P := ⟨fun i => if i.val = 0 then a else 0⟩

private def product (x y : Element P) : Element P := ⟨P.mul x.coeff y.coeff⟩

private def powers (x : Element P) : Nat → Element P
  | 0 => scalar P 1
  | n+1 => product (powers x n) x

instance (P : Product k d) : CommRing (Element P) where
  add x y := ⟨fun i => x.coeff i + y.coeff i⟩
  neg x := ⟨fun i => -x.coeff i⟩
  sub x y := ⟨fun i => x.coeff i - y.coeff i⟩
  mul := product
  ofNat n := ⟨scalar P (OfNat.ofNat n)⟩
  natCast := ⟨fun n => scalar P (n : k)⟩
  intCast := ⟨fun n => scalar P (n : k)⟩
  nsmul := ⟨fun n x => ⟨fun i => (n : k)*x.coeff i⟩⟩
  zsmul := ⟨fun n x => ⟨fun i => (n : k)*x.coeff i⟩⟩
  npow := ⟨powers⟩
  add_zero x := by apply ext; funext i; change x.coeff i + (if i.val = 0 then 0 else 0) = _; simp [Semiring.add_zero]
  add_comm x y := ext (funext (fun i => Semiring.add_comm _ _))
  add_assoc x y z := ext (funext (fun i => Semiring.add_assoc _ _ _))
  mul_assoc x y z := ext (P.assoc _ _ _)
  mul_comm x y := ext (P.comm _ _)
  mul_one x := by
    apply ext
    change P.mul x.coeff (scalar P 1).coeff = x.coeff
    dsimp [scalar]
    rw [P.comm, P.scalar]
    simp [Semiring.one_mul]
  one_mul x := by apply ext; exact (P.scalar 1 _).trans (by simp [Semiring.one_mul])
  right_distrib x y z := by
    apply ext
    exact (P.comm _ _).trans ((P.add _ _ _).trans (by rw [P.comm z.coeff x.coeff, P.comm z.coeff y.coeff]; rfl))
  left_distrib x y z := ext (P.add _ _ _)
  zero_mul x := by
    apply ext
    change P.mul (scalar P 0).coeff x.coeff = (scalar P 0).coeff
    dsimp [scalar]
    rw [P.scalar]
    simp [Semiring.zero_mul]
  mul_zero x := by
    apply ext
    exact (P.comm _ _).trans ((P.scalar 0 _).trans (by simp [scalar, Semiring.zero_mul]))
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel x := by
    apply ext; funext i
    change -x.coeff i + x.coeff i = if i.val = 0 then 0 else 0
    simp [Ring.neg_add_cancel]
  sub_eq_add_neg x y := ext (funext (fun i => Ring.sub_eq_add_neg _ _))
  ofNat_succ n := by
    apply ext; funext i
    change (if i.val = 0 then OfNat.ofNat (n+1) else 0) =
      (if i.val = 0 then OfNat.ofNat n else 0) + (if i.val = 0 then 1 else 0)
    by_cases h : i.val = 0
    · simpa only [h, ↓reduceIte] using Semiring.ofNat_succ (α := k) n
    · simp [h, Semiring.add_zero]
  ofNat_eq_natCast n := congrArg (scalar P) (Semiring.ofNat_eq_natCast n)
  nsmul_eq_natCast_mul n x := ext (P.scalar (n:k) _).symm
  neg_zsmul n x := by apply ext; funext i; exact (by change ((-n : Int) : k)*_ = -((n:k)*_); rw [Ring.intCast_neg, Ring.neg_mul])
  zsmul_natCast_eq_nsmul n x := by apply ext; funext i; change ((n:Int):k)*_ = (n:k)*_; rw [Ring.intCast_natCast]
  intCast_ofNat n := congrArg (scalar P) (Ring.intCast_ofNat n)
  intCast_neg n := by
    apply ext; funext i
    change (if i.val = 0 then ((-n:Int):k) else 0) = -(if i.val = 0 then (n:k) else 0)
    split <;> simp_all [Ring.intCast_neg, AddCommGroup.neg_zero]

theorem scalar_mul (P : Product k d) (a : k) (x : Element P) :
    (scalar P a * x).coeff = fun i => a * x.coeff i := P.scalar a _

theorem coeff_mul (x y : Element P) (i) : (x*y).coeff i = P.mul x.coeff y.coeff i := rfl

@[simp] theorem coeff_add (x y : Element P) (i) : (x+y).coeff i = x.coeff i + y.coeff i := rfl
@[simp] theorem coeff_neg (x : Element P) (i) : (-x).coeff i = -x.coeff i := rfl
@[simp] theorem coeff_zero (i) : (0 : Element P).coeff i = 0 := by
  change (if i.val = 0 then 0 else 0) = 0; simp

theorem ext_coeff {x y : Element P} (h : ∀ i, x.coeff i = y.coeff i) : x = y := ext (funext h)

theorem scalar_add (P : Product k d) (a b : k) :
    scalar P (a+b) = scalar P a + scalar P b := by
  apply ext_coeff; intro i
  simp only [coeff_add, scalar]
  by_cases hi : i.val = 0 <;> simp [hi, Semiring.add_zero]

theorem scalar_product (P : Product k d) (a b : k) :
    scalar P (a*b) = scalar P a * scalar P b := by
  apply ext
  rw [scalar_mul]
  funext i
  dsimp [scalar]
  split <;> simp_all [Semiring.mul_zero]

theorem scalar_pow (P : Product k d) (a : k) (n : Nat) :
    (scalar P a)^n = scalar P (a^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | succ n ih => rw [Semiring.pow_succ, ih, ← scalar_product, Semiring.pow_succ]

end Element
theorem pow_mul {A : Type} [CommRing A] (x : A) (m n : Nat) :
    x^(m*n) = (x^m)^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

private theorem pow_iter {A : Type} [CommRing A] (σ : A → A) {p : Nat}
    (frob : ∀ x, σ x = x^p) (d : Nat) (x : A) : iterN σ d x = x^(p^d) := by
  induction d with
  | zero => exact (Semiring.pow_one x).symm
  | succ d ih => rw [iterN, frob, ih, Nat.pow_succ, pow_mul]

/-- A periodic p-power map with scalar fixed ring makes the algebra a field.
    For nonzero x, x^(q-1) is a nonzero idempotent fixed by Frobenius. -/
def cyclicOfFrobenius {k : Type} [Field k] {p d : Nat} (P : Product k d)
    (hd : 0 < d) (hp : 2 < p^d) (pp : 0 < p)
    (σ : Element P → Element P) (frob : ∀ x, σ x = x^p)
    (period : ∀ x, iterN σ d x = x)
    (fixed : ∀ x, σ x = x → ∃ a, Element.scalar P a = x)
    (onScalar : ∀ a, σ (Element.scalar P a) = Element.scalar P a)
    (add : ∀ x y, σ (x+y) = σ x + σ y) (neg : ∀ x, σ (-x) = -σ x) :
    CyclicExt k d := by
  let q := p^d
  let emb := Element.scalar P
  have inj {a b : k} (h : emb a = emb b) : a = b := by
    have e := congrArg (fun x : Element P => x.coeff ⟨0,hd⟩) h
    simpa [emb, Element.scalar] using e
  have embMul (a b : k) : emb (a*b) = emb a * emb b := by
    exact Element.scalar_product P a b
  have nz : (0:Element P) ≠ 1 := fun h => Field.zero_ne_one (α := k) (inj h)
  have cycle (x : Element P) : x^q = x := (pow_iter σ frob d x).symm.trans (period x)
  let inv := fun x : Element P => x^(q-2)
  have iz : inv 0 = 0 := by
    dsimp [inv]
    rw [show q-2 = (q-3)+1 by dsimp [q]; omega, Semiring.pow_succ, Semiring.mul_zero]
  have cancel (x : Element P) (hx : x ≠ 0) : x * inv x = 1 := by
    let u := x^(q-1)
    have ux : u*x = x := by
      dsimp [u]
      rw [← Semiring.pow_succ, show q-1+1 = q by dsimp [q]; omega, cycle]
    have ne : u ≠ 0 := by intro h; rw [h, Semiring.zero_mul] at ux; exact hx ux.symm
    have idemp : u*u = u := by
      have w : u = x * inv x := by
        dsimp [u, inv]
        rw [CommSemiring.mul_comm, ← Semiring.pow_succ, show q-2+1 = q-1 by dsimp [q]; omega]
      calc
        u*u = u*(x*inv x) := congrArg (u * ·) w
        _ = (u*x)*inv x := (Semiring.mul_assoc ..).symm
        _ = u := by rw [ux, ← w]
    have stable (n : Nat) : u^(n+1) = u := by
      induction n with
      | zero => exact Semiring.pow_one u
      | succ n ih => rw [Semiring.pow_succ, ih, idemp]
    have fu : σ u = u := by rw [frob, ← Nat.sub_add_cancel pp]; exact stable _
    obtain ⟨a, ha⟩ := fixed u fu
    change emb a = u at ha
    have aa : a*a = a := inj (by rw [embMul, ha, idemp])
    have an : a ≠ 0 := by rintro rfl; exact ne ha.symm
    have one : a = 1 := by
      have eq := congrArg (fun z => z*a⁻¹) aa
      simpa only [Semiring.mul_assoc, Field.mul_inv_cancel an, Semiring.mul_one] using eq
    change x * x^(q-2) = 1
    rw [CommSemiring.mul_comm, ← Semiring.pow_succ, show q-2+1 = q-1 by dsimp [q]; omega]
    exact ha.symm.trans (congrArg emb one)
  let F := fieldOfInverse inv nz iz cancel
  exact {
    E := Element P
    fieldE := F
    ι := emb
    ι_zero := rfl
    ι_one := rfl
    ι_add := Element.scalar_add P
    ι_mul := embMul
    ι_neg := by
      intro a; apply Element.ext; funext i
      change (if i.val = 0 then -a else 0) = -(if i.val = 0 then a else 0)
      by_cases hi : i.val = 0 <;> simp [hi, AddCommGroup.neg_zero]
    ι_inj := fun _ _ h => inj h
    σ := σ
    σ_zero := onScalar 0
    σ_one := onScalar 1
    σ_add := add
    σ_mul := fun x y => by change σ (x*y) = σ x * σ y; rw [frob, frob, frob, CommSemiring.mul_pow]
    σ_neg := neg
    σ_pow := period
    σ_ι := onScalar
    desc := fixed
    toCoord := Element.coeff
    ofCoord := Element.mk
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    ofCoord_zero := by apply Element.ext; funext i; change 0 = (if i.val = 0 then (0:k) else 0); simp
    ofCoord_add := fun _ _ => rfl
    ofCoord_smul := fun a v => Element.ext (P.scalar a v).symm }

#print axioms cyclicOfFrobenius

end PathWeaverFormal.KummerAlgebra
