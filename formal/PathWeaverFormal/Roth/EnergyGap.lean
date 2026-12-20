import PathWeaverFormal.Roth.Bands
import PathWeaverFormal.EmpiricalTranslations

/-!
A large level set would yield a second sifted rectangle whose cross
energy contradicts the two neighboring energy records.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables Record
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n q i j L k s h : Nat} {A B W V U X Y H : Part n} {M a : Real}

def Qualifies (A B Y : Part n) (T : Real) (j : Nat) (x : G n) :=
  Y.xs.length ≤ 2^j*cnt Y.xs (fun y => T≤F A B (x-y))

private theorem row (v : Nat) (p : 0≤a) {x : G n} (hit : Qualifies A B Y a j x) :
    a^v ≤ dy j * Y.avg (fun y => F A B (x-y)^v) := by
  let P := fun y => a≤F A B (x-y)
  have avg : (↑(cnt Y.xs P):Real)*a^v ≤ sm Y.xs (fun y => F A B (x-y)^v) := by
    rw [← sm.indicator,← sm.right]
    apply sm.le
    intro y _
    split
    · rename_i t
      rw [Semiring.one_mul]
      exact R.pow_le p t _
    · rw [Semiring.zero_mul]
      exact R.pow0 (F_nonneg _ _ _) _
  apply R.cancelL Y.sp
  rw [show Y.size*(dy j*Y.avg (fun y => F A B (x-y)^v))=
    dy j*(Y.size*Y.avg (fun y => F A B (x-y)^v)) by grind only,Part.mean]
  apply le_trans (R.mulR (dy.upper hit) (R.pow0 p _))
  rw [Semiring.mul_assoc]
  exact R.mulL avg (dy.nn _)

theorem level_moment (p : 0≤a) (eq : dy 32*a^q=1) (pm : 0≤M)
    (qual : ∀ x ∈ H, Qualifies A B Y (a*M) j x) :
    M^q ≤ dy (j+32)*moment A B H Y q := by
  have g : (a*M)^q ≤ dy j*moment A B H Y q := by
    unfold moment
    rw [← Part.avg_mul]
    exact Part.avg_lo (fun x hx => row q (R.mul0 p pm) (qual x hx))
  rw [CommSemiring.mul_pow] at g
  have h := R.mulL g (dy.nn 32)
  rw [← Semiring.mul_assoc,eq,Semiring.one_mul,← Semiring.mul_assoc,← dy.add,Nat.add_comm] at h
  exact h

theorem level_big (pq : 65536≤q) (lower : dy (8*q)≤M^(64*q)) (pm : 0≤M)
    (small : 65536*j≤10*q)
    (hold : M^q ≤ dy (j+32)*a) : 1≤a := by
  have p : dy (j+32)≤M^q := by
    apply R.of_pow (R.pow0 pm q) (by decide : 0<64)
    rw [← dy.mul,← pow_mul,Nat.mul_comm q]
    apply le_trans _ lower
    exact dy.mono (by omega)
  apply R.cancelL (dy.pos (j+32))
  rw [Semiring.mul_one]
  exact le_trans p hold

variable [NeZero n]
private theorem beyond {i r t : Nat} (pm : 0≤M)
    (em : dy i ≤ M^(64*q))
    (m : M^q ≤ dy (j+33)*cross A B X Y^q)
    (left : energy A B X^(64*q)<dy (r+1))
    (right : energy A B Y^(64*q)<dy (t+1)) :
    2*i ≤ (j+33)*128+(r+1+(t+1)) := by
  let E := cross A B X Y
  let K := 64*q
  have g : dy (2*i)≤M^(q*128) := by
    rw [Nat.two_mul,dy.add,show q*128=64*q+64*q by omega,Semiring.pow_add]
    exact R.mono em em (dy.nn _) (R.pow0 pm _)
  have e1 : M^(q*128)≤dy ((j+33)*128)*(E*E)^K := by
    have t := R.pow_le (R.pow0 pm q) m 128
    rw [CommSemiring.mul_pow,← dy.mul,← pow_mul,← pow_mul] at t
    change M^(q*128) ≤ dy ((j+33)*128)*E^(q*128) at t
    have eq : E^(q*128)=(E*E)^K := by
      rw [show q*128=2*K by unfold K;omega,pow_mul,Semiring.pow_succ E 1,Semiring.pow_one]
    rwa [eq] at t
  have e2 : (E*E)^K ≤ dy (r+1+(t+1)) := by
    apply le_trans (R.pow_le (R.sq E) (cauchy A B X Y) K)
    rw [CommSemiring.mul_pow,dy.add]
    exact R.mono (le_of_lt left) (le_of_lt right)
      (R.pow0 (cross_nonneg _ _ _ _) _) (dy.nn _)
  apply dy.le_iff.mp
  rw [dy.add]
  exact le_trans (le_trans g e1) (R.mulL e2 (dy.nn _))

theorem forbid (z : Nat → Nat) (st : Stable z q h i) (jp : 0<j) (sj : s+65536*j=i+1)
    (pm : 0≤M) (em : dy (z i)≤M^(64*q))
    (m : M^q ≤ dy (j+32)*(2*cross A B X Y^q))
    (left : energy A B X^(64*q)<dy (z s+1))
    (right : energy A B Y^(64*q)<dy (z (i+1)+1)) : False := by
  have l : M^q ≤ dy (j+33)*cross A B X Y^q := by
    rw [show j+33=j+32+1 by omega,dy.add,dy.one,Semiring.mul_assoc]
    exact m
  have ub := beyond pm em l left right
  have lb := st.2 _ _ jp sj
  omega

end
end PathWeaverFormal.Roth
