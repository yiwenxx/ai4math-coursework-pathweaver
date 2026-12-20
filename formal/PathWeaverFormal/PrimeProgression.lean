import PathWeaverFormal.FinFieldInstances

namespace PathWeaverFormal.PrimeProgression
open Lean.Grind PrimeResidues FinFieldInstances KummerAlgebra
attribute [local instance] Semiring.natCast

theorem prime_factor (a : Nat) (ha : 1<a) : ∃ p, IsPrime p ∧ p ∣ a := by
  classical
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hp : IsPrime a
    · exact ⟨a,hp,Nat.dvd_refl _⟩
    have proper : ∃ d, d ∣ a ∧ d ≠ 1 ∧ d ≠ a := by
      apply Classical.byContradiction
      intro none
      apply hp
      refine ⟨ha, fun d div => ?_⟩
      by_cases one : d=1
      · exact Or.inl one
      · exact Or.inr (Classical.byContradiction (fun ne => none ⟨d,div,one,ne⟩))
    obtain ⟨d,div,nonunit,ne⟩ := proper
    have pos : d≠0 := by intro eq; subst d; simp at div; omega
    have := Nat.le_of_dvd (by omega) div
    obtain ⟨p,prime,small⟩ := ih d (by omega) (by omega)
    exact ⟨p,prime,Nat.dvd_trans small div⟩

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

private theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem divides_factorial {p n : Nat} (hp : 0<p) (hn : p≤n) : p ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : p=n+1
    · exact ⟨_, by rw [eq, factorial]⟩
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- Φ₁₅(1+y), in Horner form with positive integer coefficients. -/
def cyclotomicValue (y : Nat) := 1+y*(4+y*(14+y*(28+y*(39+y*(36+y*(21+y*(7+y)))))))

private theorem shift {A : Type} [CommRing A] (z : A) :
    (z+1)^8-(z+1)^7+(z+1)^5-(z+1)^4+(z+1)^3-(z+1)+1 =
      1+z*(4+z*(14+z*(28+z*(39+z*(36+z*(21+z*(7+z))))))) := by grind only

theorem cyclotomic_prime {p y : Nat} (prime : IsPrime p)
    (div : p ∣ cyclotomicValue y) (large : 5 < p) : 30*((p-1)/30)+1=p := by
  letI : NeZero p := ⟨by have := prime.1; omega⟩
  letI := PrimeResidues.field prime
  let z : Fin p := (y : Fin p)
  let x := z+1
  have root := (IsCharP.natCast_eq_zero_iff (α := Fin p) p _).mpr (Nat.mod_eq_zero_of_dvd div)
  simp only [cyclotomicValue, Semiring.natCast_add, Semiring.natCast_mul] at root
  change 1+z*(4+z*(14+z*(28+z*(39+z*(36+z*(21+z*(7+z))))))) = 0 at root
  have phi : x^8-x^7+x^5-x^4+x^3-x+1 = 0 := (shift z).trans root
  have three : (x^5)^2+x^5+1=0 := calc
    _ = (x^8-x^7+x^5-x^4+x^3-x+1)*(x^2+x+1) := by grind only
    _ = 0 := by rw [phi, Semiring.zero_mul]
  have five : (x^3)^4+(x^3)^3+(x^3)^2+x^3+1=0 := calc
    _ = (x^8-x^7+x^5-x^4+x^3-x+1)*(x^4+x^3+x^2+x+1) := by grind only
    _ = 0 := by rw [phi, Semiring.zero_mul]
  have order : x^(15:Nat)=1 := calc
    _ = 1 + ((x^5)^2+x^5+1)*(x^5-1) := by grind only
    _ = 1 := by rw [three, Semiring.zero_mul, AddCommMonoid.add_zero]
  have nz (a : Nat) (pos : 0<a) (lt : a<p) : (OfNat.ofNat a : Fin p) ≠ 0 :=
    fun h => Nat.ne_of_gt pos ((IsCharP.ofNat_eq_zero_iff_of_lt p lt).mp h)
  have no3 : x^(5:Nat) ≠ 1 := by
    intro one
    rw [one] at three
    exact nz 3 (by decide) (by omega) (by grind only)
  have no5 : x^(3:Nat) ≠ 1 := by
    intro one
    rw [one] at five
    exact nz 5 (by decide) (by omega) (by grind only)
  have factor (a d : Nat) (ad : a*d=15) (nontrivial : x^a≠1)
      (hd : 0<d) (inverses : ∀ i : Fin d, i.val ≠ 0 → ∃ u s : Fin d, i.val*u.val = d*s.val+1) :
      d ∣ p-1 := by
    have od : (x^a)^d=1 := by rw [← pow_mul, ad, order]
    have nonzero : x^a≠0 := by
      intro zero
      rw [zero, show d=(d-1)+1 by omega, Semiring.pow_succ, Semiring.mul_zero] at od
      exact Field.zero_ne_one od
    exact period_dvd hd od nontrivial inverses (prime_fermat prime _ nonzero)
  have d3 := factor 5 3 (by decide) no3 (by decide) (by decide)
  have d5 := factor 3 5 (by decide) no5 (by decide) (by decide)
  have odd : p%2 ≠ 0 := by
    intro even
    rcases prime.2 2 (Nat.dvd_of_mod_eq_zero even) with h|h <;> omega
  omega

/-- Euclid's argument with Φ₁₅(1+(M+5)!) produces arbitrarily large primes 1 mod 30. -/
theorem unbounded_primes (M : Nat) : ∃ n, M < 30*n+1 ∧ IsPrime (30*n+1) := by
  let y := factorial (M+5)
  have yPos := factorial_pos (M+5)
  have value : 1 < cyclotomicValue y := by
    have : 0 < y*(4+y*(14+y*(28+y*(39+y*(36+y*(21+y*(7+y))))))) :=
      Nat.mul_pos yPos (by omega)
    unfold cyclotomicValue
    omega
  obtain ⟨p,prime,div⟩ := prime_factor _ value
  have large : M+5 < p := by
    apply Classical.byContradiction
    intro h
    have d : p ∣ y := divides_factorial (by have := prime.1; omega) (by omega)
    have one := (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd d _)).mpr (show p ∣ 1 + y * _ from div)
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    have := prime.1
    omega
  have eq := cyclotomic_prime prime div (by omega)
  refine ⟨(p-1)/30, by omega, ?_⟩
  rw [eq]
  exact prime

theorem unbounded_admissible (M : Nat) : ∃ p, M < p ∧ DigitAsymptotic.Admissible p := by
  obtain ⟨n, large, prime⟩ := unbounded_primes M
  exact ⟨_, large, admissible_of_prime prime⟩

#print axioms unbounded_primes
#print axioms unbounded_admissible
end PathWeaverFormal.PrimeProgression
