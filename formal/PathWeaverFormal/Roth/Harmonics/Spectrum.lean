import PathWeaverFormal.Roth.Harmonics.Lift

/-! Each nearly maximal coefficient contributes a full block of binary multiples. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m p q a b d t j : Nat} [NeZero n] {r : Primitive n} {x k : G n} {s : Real}

def tall (r : Primitive n) (Z : Part n) (u : Nat) (k : G n) :=
  dy (u+1)*(1-(r.coeff Z k).mag)≤1

def depth (u : Nat) := u/4+1

theorem double_norm (r : Primitive n) (Z : Part n) (k : G n) :
    1-(r.coeff Z (k+k)).norm≤4*(1-(r.coeff Z k).norm) := by
  have f (i) : (r.coeff Z i).norm=
      Z.avg (fun x => Z.avg (fun y => (r.char i (x-y)).re)) := by
    have h := r.corr_coeff Z Z i
    rw [C.mul_conj] at h
    simp only [← Part.complex_re,h,C.re_ofR]
  rw [f,f]
  have w (x y) : 1-(r.char (k+k) (x-y)).re≤4*(1-(r.char k (x-y)).re) := by
    rw [r.key_add,C.re_mul]
    have h := C.sq_mag (r.char k (x-y))
    rw [r.mag,C.norm] at h
    have := R.sq (1-(r.char k (x-y)).re)
    grind only
  have h := Part.avg_le (X:=Z) (fun x _ => Part.avg_le (X:=Z) (fun y _ => w x y))
  simp only [Part.avg_sub,Part.avg_mul,Part.avg_const] at h
  exact h

theorem defects (r : Primitive n) (Z : Part n) (k : G n) (a : Nat) :
    1-(r.coeff Z ((↑(2^a:Nat):G n)*k)).norm≤
      dy (2*a+1)*(1-(r.coeff Z k).mag) := by
  induction a with
  | zero =>
    rw [Nat.pow_zero,Semiring.natCast_one,Semiring.one_mul,← C.sq_mag,dy.one]
    have := R.sq (1-(r.coeff Z k).mag)
    grind only
  | succ a ih =>
    let w := (↑(2^a:Nat):G n)*k
    have e : (↑(2^(a+1):Nat):G n)*k=w+w := by
      rw [Nat.pow_succ',Semiring.natCast_mul,show (↑(2:Nat):G n)=1+1 by
        change (↑(Nat.succ 1):G n)=_;rw [Semiring.natCast_succ,Semiring.natCast_one]]
      unfold w;grind only
    rw [e,show 2*(a+1)+1=2+(2*a+1) by omega,dy.add,show dy 2=4 by unfold dy;grind only]
    have := double_norm r Z w
    change 1-(r.coeff Z w).norm≤_ at ih
    grind only

theorem multiples {u i : Nat} {Z : Part n} (h : tall r Z u k)
    (hi : i<depth u) : r.Spec Z 2 ((↑(2^i:Nat):G n)*k) := by
  unfold tall at h
  unfold depth at hi
  unfold Spec
  by_cases z : u=0
  · subst u
    rw [show i=0 by omega,Nat.pow_zero,Semiring.natCast_one,Semiring.one_mul]
    rw [dy.one] at h
    grind only
  have p := r.coeff_le Z k
  have v := defects r Z k i
  have q := R.mulR (dy.mono (show 1+(2*i+1)≤u+1 by omega))
    (show 0≤1-(r.coeff Z k).mag by grind only)
  rw [dy.add,dy.one] at q
  rw [← C.sq_mag] at v
  let a := (r.coeff Z ((↑(2^i:Nat):G n)*k)).mag
  change 1-a*a≤_ at v
  change 1≤2*a
  apply Classical.byContradiction
  intro no
  have nn : 0≤a := C.mag_nonneg _
  have := R.mul0 (by grind only : 0≤1-2*a) (by grind only : 0≤1+2*a)
  grind only

end
end PathWeaverFormal.Roth.Restart.Harmonics
