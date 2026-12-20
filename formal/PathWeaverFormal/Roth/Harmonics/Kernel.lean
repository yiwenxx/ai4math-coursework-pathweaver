import PathWeaverFormal.Roth.Harmonics.Divisor

/-! Short geometric sums detect torsion and select a root near one. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m p q a b d t j : Nat} [NeZero n] {r : Primitive n} {x k : G n} {s : Real}

def kernel (r : Primitive n) (d : Nat) (x : G n) : C :=
  sm (List.range d) (fun i => r.char (↑i) x)

theorem telescope (r : Primitive n) (d : Nat) (x : G n) :
    (r.char 1 x-1)*kernel r d x = r.char (d:G n) x-1 := by
  induction d with
  | zero =>
    rw [kernel,List.range_zero,sm.nil,Semiring.natCast_zero,r.trivial]
    grind only
  | succ d ih =>
    unfold kernel at *
    rw [List.range_succ,sm.append,sm.cons,sm.nil,Semiring.natCast_succ,r.key_add]
    grind only

theorem close_root (pd : 0<d) (torsion : (d:G n)*x=0)
    (small : (d:Real)*r.gap 1 x≤1/2) : x=0 := by
  have low : 0<(kernel r d x).re := by
    rw [kernel,sm.re]
    have pos := R.natP pd
    have w := sm.above (xs:=List.range d) (b:=1/2)
      (f:=fun i => (r.char (↑i) x).re) (by
        intro i hi
        have z := le_trans (mul_gap r x 1 i)
          (le_trans (R.mulR (R.nat_le.mpr (Nat.le_of_lt (List.mem_range.mp hi)))
            (show 0≤r.gap 1 x from C.mag_nonneg _)) small)
        rw [← swap_gap,Semiring.one_mul,Primitive.gap] at z
        have e := C.neg_re_le (r.char (↑i) x-1)
        rw [C.re_sub] at e
        have one : (1:C).re=1 := rfl
        grind only)
    rw [List.length_range] at w
    grind only
  have z := telescope r d x
  rw [← Semiring.one_mul (↑d:G n),swap_mul,torsion,r.at_zero] at z
  have f : r.char 1 x-1=0 := C.mul_eq_zero
    (by rw [CommRing.mul_comm _ (_-1),z];grind only)
    (show kernel r d x≠0 by intro h;rw [h] at low;change (0:Real)<0 at low;grind only)
  exact r.faithful (by rw [r.symm];grind only)

theorem kernel_zero (r : Primitive n) (torsion : (d:G n)*x=0)
    (nz : x≠0) : kernel r d x=0 := by
  have z := telescope r d x
  rw [← Semiring.one_mul (↑d:G n),swap_mul,torsion,r.at_zero] at z
  exact C.mul_eq_zero (by rw [z];grind only) (fun h => nz (r.faithful (by rw [r.symm];grind only)))

theorem cycle (r : Primitive n) (eq : t*d=n) (pt : 0<t) (pd : 0<d) (x : G n) :
    sm (List.range d) (fun j => kernel r d (x+(↑j:G n)*↑t))=C.ofR (d:Real) := by
  let f (i j : Nat) := r.char (↑i) (x+(↑j:G n)*↑t)
  change sm (List.range d) (fun j => sm (List.range d) (fun i => f i j))=_
  rw [sm.swap,sm.single (x:=0) List.nodup_range (List.mem_range.mpr pd)]
  · simp only [f,Semiring.natCast_zero,r.trivial,sm.const,Semiring.mul_one,List.length_range]
    rfl
  intro i hi ni
  have it : ((i:G n)*↑t)≠0 := by
    rw [← Semiring.natCast_mul,Ne,cast_zero]
    have u := Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hi) pt
    rw [eq] at u
    exact fun h => Nat.not_le_of_lt (by rw [Nat.mul_comm];exact u : i*t<n)
      (Nat.le_of_dvd (Nat.mul_pos (by omega) pt) h)
  have dn : (d:G n)*((i:G n)*↑t)=0 := by
    rw [show (d:G n)*((i:G n)*↑t)=↑i*((t:G n)*↑d) by grind only,
      ← Semiring.natCast_mul,eq,(cast_zero n).mpr (Nat.dvd_refl _),Semiring.mul_zero]
  have w : sm (List.range d) (f i)=r.char (↑i) x * kernel r d ((i:G n)*↑t) := by
    rw [kernel,← sm.mul]
    apply sm.eq
    intro j _
    unfold f
    rw [r.add,rotate,r.symm ((i:G n)*↑t)]
  rw [w,kernel_zero r dn it,Semiring.mul_zero]

theorem pick_root (r : Primitive n) (eq : t*d=n) (pt : 0<t) (pd : 0<d) (x : G n) :
    ∃ j : Nat, r.gap 1 (x+(↑j:G n)*↑t) ≤ r.gap d x := by
  have l := congrArg C.re (cycle r eq pt pd x)
  rw [sm.re,C.re_ofR] at l
  obtain ⟨j,_,high⟩ := sm.pick_high (xs:=List.range d)
    (f:=fun j => (kernel r d (x+(↑j:G n)*↑t)).re) (b:=1)
    (by rw [List.length_range];exact pd) (by rw [List.length_range,Semiring.mul_one,l];exact le_refl _)
  let y := x+(↑j:G n)*↑t
  have u := R.mulL (le_trans high (C.re_le _)) (show 0≤r.gap 1 y from C.mag_nonneg _)
  have a : (d:G n)*y=(d:G n)*x := by
    have dt : (t:G n)*↑d=0 := by rw [← Semiring.natCast_mul,eq];exact (cast_zero _).mpr (Nat.dvd_refl _)
    unfold y;grind only
  refine ⟨j,?_⟩
  rw [Semiring.mul_one,Primitive.gap,← C.mag_mul,telescope] at u
  rw [← Semiring.one_mul (d:G n),swap_mul,a,← swap_mul,Semiring.one_mul] at u
  exact u

end
end PathWeaverFormal.Roth.Restart.Harmonics
