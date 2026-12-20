import PathWeaverFormal.Roth.Restart.Extract

/-! The incidence table for a high spectral moment is assembled by alternating the two signs of a random shift. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Split
variable {n h t : Nat} [NeZero n] (r : Primitive n)
  {τ : Type} {A : Panel n τ} {S : Source n} {B : Part n} {w : G n → Real}

def amp (X : Part n) (t : Nat) (k : G n) := (r.coeff X k).norm^t
def mass (w : G n → Real) (X : Part n) (t : Nat) := whole (fun k => w k*amp r X t k)

def Series {τ : Type} (A : Panel n τ) (p : G n → C) :=
  ∀ x, C.ofR (A.value x) = whole (fun k => p k*r.char k x)

variable {r} {p : G n → C}

theorem Series.sub (s : Series r A p) (X : Part n) :
    Series r (A.mix X id) (fun k => p k*(r.coeff X k).conj) := by
  unfold Series at s
  intro x
  change C.ofR (X.avg (fun y => A.value (x-y))) = _
  simp only [← Part.complex_ofR,s,whole,Part.complex_sm,Part.complex_left,r.sub,
    Part.complex_conj,Primitive.coeff]
  apply sm.eq
  intro k _
  grind only

theorem Series.add (s : Series r A p) (X : Part n) :
    Series r (A.mix X (fun i => -i)) (fun k => p k*r.coeff X k) := by
  unfold Series at s
  intro x
  change C.ofR (X.avg (fun y => A.value (x- -y))) = _
  simp only [show ∀ y, x- -y=x+y by intro y;grind only,
    ← Part.complex_ofR,s,whole,Part.complex_sm,Part.complex_left,r.add,Primitive.coeff]
  apply sm.eq
  intro k _
  grind only

theorem Series.step (s : Series r A p) (X : Part n) :
    Series r ((A.mix X (fun i => -i)).mix X id)
      (fun k => p k*C.ofR (r.coeff X k).norm) := by
  have q := (s.add X).sub X
  simp only [Semiring.mul_assoc,C.mul_conj] at q
  exact q

omit [NeZero n] in
theorem Series.integrate (s : Series r A p) (X : Part n) :
    C.ofR (X.avg A.value) = whole (fun k => p k*r.coeff X k) := by
  unfold Series at s
  simp only [← Part.complex_ofR,s,whole,Part.complex_sm,Part.complex_left,Primitive.coeff]

theorem Series.translate (s : Series r A p) (u : G n) (Y Z : Part n) :
    C.ofR ((A.move u).mean Y Z) =
      whole (fun k => p k*((r.coeff Y k*(r.coeff Z k).conj)*r.char k u)) := by
  unfold Series at s
  change C.ofR (Y.avg (fun y => Z.avg (fun z => A.value (y-z+u)))) = _
  simp only [← Part.complex_ofR,s,whole,Part.complex_sm,Part.complex_left,
    r.add,Part.complex_right,r.sub,Part.complex_conj,Primitive.coeff]

theorem make (r : Primitive n) (price : Price S B h) (X : Part n) (t : Nat) :
    ∃ (τ : Type) (A : Panel n τ), A.valid h ∧
      Series r A (fun k => C.ofR (weight r S B k*amp r X t k)) := by
  induction t with
  | zero =>
    refine ⟨_,Tests.panel S B,Tests.cost price,?_⟩
    simp only [amp,Semiring.pow_zero,Semiring.mul_one]
    exact inversion r S B
  | succ t ih =>
    obtain ⟨τ,A,c,s⟩ := ih
    refine ⟨_,_,Panel.mix_valid (Panel.mix_valid c X (fun i => -i)) X id,?_⟩
    simp only [amp,Semiring.pow_succ,← Semiring.mul_assoc,C.ofR_mul]
    have q := s.step X
    simp only [amp,C.ofR_mul] at q
    exact q

def signal (r : Primitive n) (w : G n → Real) (X : Part n) (t : Nat) (k : G n) :=
  C.ofR (w k*amp r X t k)*(r.coeff X k).conj

omit [NeZero n] in
theorem read_signal {X : Part n} (s : Series r A (signal r w X t)) :
    X.avg A.value=mass r w X (t+1) := by
  have eq := s.integrate X
  have cn (z : C) : z.conj*z=C.ofR z.norm := by rw [CommRing.mul_comm,C.mul_conj]
  simp only [signal,Semiring.mul_assoc,cn,← C.ofR_mul,whole,← sm.ofR] at eq
  have aux := congrArg C.re eq
  simp only [C.re_ofR] at aux
  rw [aux]
  simp only [mass,whole,amp,Semiring.pow_succ]

def mixed (r : Primitive n) (w : G n → Real) (X Y Z : Part n) (t : Nat) :=
  whole (fun k => w k*(amp r X t k*(r.coeff X k).mag*
    ((r.coeff Y k).mag*(r.coeff Z k).mag)))

theorem mixed_le {X : Part n} (s : Series r A (signal r w X t))
    (nn : ∀ k, 0≤w k) (u : G n) (Y Z : Part n) :
    (A.move u).mean Y Z ≤ mixed r w X Y Z t := by
  have a := C.re_le (C.ofR ((A.move u).mean Y Z))
  rw [C.re_ofR,s.translate] at a
  apply le_trans (le_trans a (sm.mag _ _))
  apply sm.le
  intro k _
  have p : 0≤w k*amp r X t k := R.mul0 (nn k)
    (R.pow0 (by rw [← C.sq_mag];exact R.sq _) _)
  simp only [signal,C.mag_mul,C.mag_ofR p,C.mag_conj,r.mag]
  exact le_of_eq (by grind only)
end Split
end
end PathWeaverFormal.Roth.Restart
