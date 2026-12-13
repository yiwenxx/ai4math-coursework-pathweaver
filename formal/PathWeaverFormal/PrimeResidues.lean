import PathWeaverFormal.KummerAlgebra

namespace PathWeaverFormal.PrimeResidues
open Lean.Grind KummerAlgebra
attribute [local instance] Semiring.natCast

/-- The usual divisor characterization of a prime natural number. -/
def IsPrime (p : Nat) : Prop := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p

/-- Euclidean coefficients evaluated directly in the residue ring. -/
private def bezout (k : Type) [CommRing k] (a b : Nat) : k × k :=
  if _h : a = 0 then (0,1) else
    let v := bezout k (b%a) a
    (v.2 - ((b/a : Nat) : k) * v.1, v.1)
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem bezout_eq (k : Type) [CommRing k] (a b : Nat) :
    (bezout k a b).1 * (a : k) + (bezout k a b).2 * (b : k) = (a.gcd b : k) := by
  rw [bezout]
  split
  · subst a; simp [Semiring.zero_mul, Semiring.one_mul, AddCommMonoid.zero_add]
  · have ih := bezout_eq k (b%a) a
    rw [Nat.gcd_rec]
    have div := congrArg (fun m : Nat => (m:k)) (Nat.mod_add_div b a)
    simp only [Semiring.natCast_add, Semiring.natCast_mul] at div
    dsimp only
    rw [← ih]
    grind only
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

theorem cast_val {p : Nat} [NeZero p] (a : Fin p) : (a.val : Fin p) = a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem modulus_zero (p : Nat) [NeZero p] : (p : Fin p) = 0 := by
  apply Fin.ext
  exact (Nat.mod_self p).trans (Nat.zero_mod _).symm

/-- Bézout inversion on the usual modular operations gives a field at every prime. -/
@[instance_reducible] def field {p : Nat} [NeZero p] (prime : IsPrime p) : Field (Fin p) := by
  let inv (a : Fin p) := if a=0 then 0 else (bezout (Fin p) a.val p).1
  apply fieldOfInverse inv
  · intro h
    have eq := congrArg Fin.val h
    change 0%p = 1%p at eq
    rw [Nat.zero_mod, Nat.mod_eq_of_lt prime.1] at eq
    contradiction
  · simp [inv]
  · intro a ha
    have nz : a.val ≠ 0 := by
      intro h
      apply ha
      apply Fin.ext
      exact h.trans (Nat.zero_mod _).symm
    have cop : a.val.gcd p = 1 := by
      rcases prime.2 _ (Nat.gcd_dvd_right a.val p) with one | eq
      · exact one
      · have := Nat.gcd_le_left p (Nat.pos_of_ne_zero nz)
        have := a.isLt
        omega
    have h := bezout_eq (Fin p) a.val p
    rw [cast_val, modulus_zero, Semiring.mul_zero, AddCommMonoid.add_zero, cop, Semiring.natCast_one] at h
    simpa only [inv, ite_eq_right ha, CommSemiring.mul_comm a] using h

#print axioms field
end PathWeaverFormal.PrimeResidues
