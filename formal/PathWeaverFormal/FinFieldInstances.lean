import PathWeaverFormal.KummerFrobenius
import PathWeaverFormal.PrimeResidues
import PathWeaverFormal.PolynomialRootCount
import PathWeaverFormal.DigitAsymptotic

namespace PathWeaverFormal.FinFieldInstances
open Lean.Grind QuinticIterationEndToEnd KummerAlgebra
attribute [local instance] Semiring.natCast
variable {k : Type} [Field k]

private theorem all3 {Q : Fin 3 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) : ∀ i, Q i := by
  intro ⟨n,hn⟩
  rcases n with _ | n
  · exact h0
  rcases n with _ | n
  · exact h1
  rcases n with _ | n
  · exact h2
  omega

/-- Coefficients of the product modulo X^3 − t in the power basis. -/
private def mul3 (t : k) (u v : Fin 3 → k) (i : Fin 3) : k :=
  match i.val with
  | 0 => u 0 * v 0 + t * (u 1 * v 2 + u 2 * v 1)
  | 1 => u 0 * v 1 + u 1 * v 0 + t * (u 2 * v 2)
  | _ => u 0 * v 2 + u 1 * v 1 + u 2 * v 0

private def product3 (t : k) : Product k 3 where
  mul := mul3 t
  assoc := by intro u v w; funext i; revert i; apply all3 <;> dsimp [mul3] <;> grind only
  comm := by intro u v; funext i; revert i; apply all3 <;> dsimp [mul3] <;> grind only
  add := by intro u v w; funext i; revert i; apply all3 <;> dsimp [mul3] <;> grind only
  scalar := by intro a v; funext i; revert i; apply all3 <;> dsimp [mul3] <;> grind only

private theorem monomials3 (t : k) :
    (∀ i : Fin 3, (basis (product3 t) 1)^i.val = basis (product3 t) i) ∧
    (basis (product3 t) 1)^3 = Element.scalar (product3 t) t := by
  let T := basis (product3 t) 1
  have start : T^(0:Nat) = basis (product3 t) 0 := by
    rw [Semiring.pow_zero]
    apply Element.ext_coeff; apply all3 <;> rfl
  have step (i : Fin 3) : basis (product3 t) i * T =
      if i.val+1 < 3 then basis (product3 t) (i+1) else Element.scalar (product3 t) t := by
    revert i; apply all3 <;> first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
    all_goals apply Element.ext_coeff; apply all3 <;>
      rw [Element.coeff_mul] <;> dsimp [T, product3, mul3, basis, Element.scalar] <;> grind only
  have h1 : T^(1:Nat) = basis (product3 t) 1 := by
    rw [Semiring.pow_succ T 0, start]
    exact step 0
  have h2 : T^(2:Nat) = basis (product3 t) 2 := by
    rw [Semiring.pow_succ T 1, h1]
    exact step 1
  have h3 : T^(3:Nat) = Element.scalar (product3 t) t := by
    rw [Semiring.pow_succ T 2, h2]
    exact step 2
  exact ⟨all3 start h1 h2, h3⟩

private theorem all5 {Q : Fin 5 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4) : ∀ i, Q i := by
  intro ⟨n,hn⟩
  rcases n with _ | n
  · exact h0
  rcases n with _ | n
  · exact h1
  rcases n with _ | n
  · exact h2
  rcases n with _ | n
  · exact h3
  rcases n with _ | n
  · exact h4
  omega

/-- Coefficients of the product modulo X^5 − t in the power basis. -/
private def mul5 (t : k) (u v : Fin 5 → k) (i : Fin 5) : k :=
  match i.val with
  | 0 => u 0 * v 0 + t * (u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1)
  | 1 => u 0 * v 1 + u 1 * v 0 + t * (u 2 * v 4 + u 3 * v 3 + u 4 * v 2)
  | 2 => u 0 * v 2 + u 1 * v 1 + u 2 * v 0 + t * (u 3 * v 4 + u 4 * v 3)
  | 3 => u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0 + t * (u 4 * v 4)
  | _ => u 0 * v 4 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 + u 4 * v 0

private def product5 (t : k) : Product k 5 where
  mul := mul5 t
  assoc := by intro u v w; funext i; revert i; apply all5 <;> dsimp [mul5] <;> grind only
  comm := by intro u v; funext i; revert i; apply all5 <;> dsimp [mul5] <;> grind only
  add := by intro u v w; funext i; revert i; apply all5 <;> dsimp [mul5] <;> grind only
  scalar := by intro a v; funext i; revert i; apply all5 <;> dsimp [mul5] <;> grind only

private theorem monomials5 (t : k) :
    (∀ i : Fin 5, (basis (product5 t) 1)^i.val = basis (product5 t) i) ∧
    (basis (product5 t) 1)^5 = Element.scalar (product5 t) t := by
  let T := basis (product5 t) 1
  have start : T^(0:Nat) = basis (product5 t) 0 := by
    rw [Semiring.pow_zero]
    apply Element.ext_coeff; apply all5 <;> rfl
  have step (i : Fin 5) : basis (product5 t) i * T =
      if i.val+1 < 5 then basis (product5 t) (i+1) else Element.scalar (product5 t) t := by
    revert i; apply all5 <;> first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
    all_goals apply Element.ext_coeff; apply all5 <;>
      rw [Element.coeff_mul] <;> dsimp [T, product5, mul5, basis, Element.scalar] <;> grind only
  have h1 : T^(1:Nat) = basis (product5 t) 1 := by
    rw [Semiring.pow_succ T 0, start]
    exact step 0
  have h2 : T^(2:Nat) = basis (product5 t) 2 := by
    rw [Semiring.pow_succ T 1, h1]
    exact step 1
  have h3 : T^(3:Nat) = basis (product5 t) 3 := by
    rw [Semiring.pow_succ T 2, h2]
    exact step 2
  have h4 : T^(4:Nat) = basis (product5 t) 4 := by
    rw [Semiring.pow_succ T 3, h3]
    exact step 3
  have h5 : T^(5:Nat) = Element.scalar (product5 t) t := by
    rw [Semiring.pow_succ T 4, h4]
    exact step 4
  exact ⟨all5 start h1 h2 h3 h4, h5⟩

private def binomialExtension {p d n : Nat} (P : Product k d) (T : Element P) (t : k)
    (monomials : (∀ i : Fin d, T^i.val = basis P i) ∧ T^d = Element.scalar P t)
    (hd : 0 < d) (pos : 0 < p) (size : 2 < p^d) (split : p = d*n+1)
    (row : pascalRow k p = 1 :: (List.replicate (p-1) 0 ++ [1]))
    (fermat : ∀ a : k, a^p = a) (order : (t^n)^d = 1)
    (off : ∀ i : Fin d, i.val ≠ 0 → (t^n)^i.val ≠ 1) : CyclicExt k d := by
  apply cyclicOfBasis P (fun i => (t^n)^i.val) hd pos size row fermat
  · have gen : T^p = Element.scalar P (t^n) * T := by
      rw [split, Semiring.pow_succ, pow_mul, monomials.2, Element.scalar_pow]
    intro i
    rw [← monomials.1 i, ← pow_mul, Nat.mul_comm i.val p, pow_mul, gen,
      CommSemiring.mul_pow, Element.scalar_pow]
  · exact Semiring.pow_zero _
  · intro i
    rw [← pow_mul, Nat.mul_comm i.val d, pow_mul, order, Semiring.one_pow]
  · exact off

/-- All checks are bounded computations in the ordinary residue ring.
    The two short order checks concern the eigenvalues on nonconstant monomials. -/
structure RadixCertificate (n : Nat) where
  positive : 0 < n
  generator : Fin (30*n+1)
  nonzero : generator ≠ 0
  units : ∀ a : Fin (30*n+1), a ≠ 0 → a^(30*n) = 1
  row : pascalRow (Fin (30*n+1)) (30*n+1) = 1 :: (List.replicate (30*n) 0 ++ [1])
  cubic : ∀ i : Fin 3, i.val ≠ 0 → (generator^(10*n))^i.val ≠ 1
  quintic : ∀ i : Fin 5, i.val ≠ 0 → (generator^(6*n))^i.val ≠ 1

private theorem smallResidue {p a : Nat} [NeZero p] (ha : 0 < a) (hlt : a < p) :
    (OfNat.ofNat a : Fin p) ≠ 0 := by
  intro h
  have eq := congrArg Fin.val h
  change a % p = 0 % p at eq
  rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at eq
  omega

/-- Fermat's identity on nonzero residues supplies a modular inverse algorithm. -/
@[instance_reducible] def residueField {n : Nat} (c : RadixCertificate n) : Field (Fin (30*n+1)) := by
  have hn := c.positive
  apply fieldOfInverse (fun a : Fin (30*n+1) => a^(30*n-1))
  · exact Ne.symm (smallResidue (a := 1) (by decide) (by omega))
  · rw [show 30*n-1 = (30*n-2)+1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  · intro a ha
    rw [CommSemiring.mul_comm a _, ← Semiring.pow_succ]
    apply Eq.trans (congrArg (fun e : Nat => a^e) (show 30*n-1+1 = 30*n by omega))
    exact c.units a ha

/-- Construct both extension records over the standard modular operations. -/
def extensions {n : Nat} (c : RadixCertificate n) :
    letI := residueField c
    CyclicExt (Fin (30*n+1)) 3 × CyclicExt (Fin (30*n+1)) 5 := by
  letI := residueField c
  have hn := c.positive
  have fermat (a : Fin (30*n+1)) : a^(30*n+1) = a := by
    rw [Semiring.pow_succ]
    by_cases ha : a = 0
    · rw [ha, Semiring.mul_zero]
    · rw [c.units a ha, Semiring.one_mul]
  have size (d : Nat) (hd : 1 ≤ d) : 2 < (30*n+1)^d := by
    have h := Nat.pow_le_pow_right (n := 30*n+1) (by omega) hd
    rw [Nat.pow_one] at h
    omega
  constructor
  · apply binomialExtension (n := 10*n) _ _ _ (monomials3 c.generator)
      (by decide) (by omega) (size 3 (by decide)) (by omega) c.row fermat _ c.cubic
    rw [← pow_mul, show 10*n*3=30*n by omega]
    exact c.units _ c.nonzero
  · apply binomialExtension (n := 6*n) _ _ _ (monomials5 c.generator)
      (by decide) (by omega) (size 5 (by decide)) (by omega) c.row fermat _ c.quintic
    rw [← pow_mul, show 6*n*5=30*n by omega]
    exact c.units _ c.nonzero

theorem admissible_of_certificate {n : Nat} (c : RadixCertificate n) :
    DigitAsymptotic.Admissible (30*n+1) := by
  letI := residueField c
  have hn := c.positive
  have hc : CharGt5 (Fin (30*n+1)) :=
    ⟨smallResidue (a := 2) (by decide) (by omega), smallResidue (a := 3) (by decide) (by omega),
      smallResidue (a := 5) (by decide) (by omega)⟩
  exact ⟨inferInstance, inferInstance, by omega, hc, ⟨(extensions c).1⟩, ⟨(extensions c).2⟩⟩

private theorem primitive_powers (w : k) {d : Nat} (order : w^d=1) (nontrivial : w≠1)
    (inverses : ∀ i : Fin d, i.val ≠ 0 → ∃ e s : Fin d, i.val*e.val = d*s.val+1) :
    ∀ i : Fin d, i.val ≠ 0 → w^i.val ≠ 1 := by
  intro i hi one
  obtain ⟨e,s,eq⟩ := inverses i hi
  apply nontrivial
  calc
    w = w^(d*s.val+1) := by rw [Semiring.pow_succ, pow_mul, order, Semiring.one_pow, Semiring.one_mul]
    _ = 1 := by rw [← eq, pow_mul, one, Semiring.one_pow]

theorem period_dvd {w : k} {d e : Nat} (hd : 0<d) (order : w^d=1) (nontrivial : w≠1)
    (inverses : ∀ i : Fin d, i.val ≠ 0 → ∃ u s : Fin d, i.val*u.val = d*s.val+1)
    (period : w^e=1) : d ∣ e := by
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro rem
  apply primitive_powers w order nontrivial inverses ⟨e%d, Nat.mod_lt _ hd⟩ rem
  calc
    w^(e%d) = w^(e%d) * (w^d)^(e/d) := by rw [order, Semiring.one_pow, Semiring.mul_one]
    _ = 1 := by rw [← pow_mul, ← Semiring.pow_add, Nat.mod_add_div, period]


theorem prime_fermat {p : Nat} [NeZero p] (prime : PrimeResidues.IsPrime p) (a : Fin p) (ha : a≠0) :
    a^(p-1)=1 := by
  letI := PrimeResidues.field prime
  have hp := prime.1
  have row := prime_row (k := Fin p) (p := p) (by omega)
    (PrimeResidues.modulus_zero _) (fun j pos lt => smallResidue (a := j) pos lt)
  have h := frobenius_natCast (product3 (1 : Fin p)) (by decide) (by omega) row a.val
  rw [PrimeResidues.cast_val] at h
  have power : a^(p-1)*a = a := (Semiring.pow_succ a (p-1)).symm.trans
    ((congrArg (fun j : Nat => a^j) (show p-1+1=p by omega)).trans h)
  have inv := Field.mul_inv_cancel ha
  calc
    a^(p-1) = a^(p-1) * (a*a⁻¹) := by rw [inv, Semiring.mul_one]
    _ = 1 := by rw [← Semiring.mul_assoc, power, inv]

/-- Every prime in the residue class 1 mod 30 has a checkable Kummer certificate. -/
def certificateOfPrime {n : Nat} (prime : PrimeResidues.IsPrime (30*n+1)) :
    RadixCertificate n := by
  letI := PrimeResidues.field prime
  have hn : 0<n := by have := prime.1; omega
  have row := prime_row (k := Fin (30*n+1)) (p := 30*n+1) (by omega)
    (PrimeResidues.modulus_zero _) (fun j pos lt => smallResidue (a := j) pos lt)
  have units (a : Fin (30*n+1)) (ha : a≠0) : a^(30*n)=1 := prime_fermat prime a ha
  let test := fun g : Fin (30*n+1) => decide (g≠0 ∧ g^(10*n)≠1 ∧ g^(6*n)≠1)
  let found := (List.finRange (30*n+1)).find? test
  have present : found.isSome := by
    obtain ⟨g,ok⟩ := PolynomialRootCount.exists_avoiding_powers
      (List.finRange (30*n+1)) (List.nodup_finRange _) (a := 10*n) (b := 6*n)
      (by omega) (by omega) (by rw [List.length_finRange]; omega)
    exact (List.isSome_find?).trans (List.any_eq_true.mpr ⟨g,List.mem_finRange g,decide_eq_true ok⟩)
  let g := found.get present
  obtain ⟨hg,h3,h5⟩ : g≠0 ∧ g^(10*n)≠1 ∧ g^(6*n)≠1 :=
    of_decide_eq_true (List.find?_some (p := test) (Option.some_get present).symm)
  have cyc (b d : Nat) (exp : b*d=30*n) : (g^b)^d=1 := by rw [← pow_mul, exp, units _ hg]
  exact ⟨hn, g, hg, units, row,
    primitive_powers _ (cyc _ 3 (by omega)) h3 (by decide),
    primitive_powers _ (cyc _ 5 (by omega)) h5 (by decide)⟩

theorem admissible_of_prime {n : Nat} (prime : PrimeResidues.IsPrime (30*n+1)) :
    DigitAsymptotic.Admissible (30*n+1) :=
  admissible_of_certificate (certificateOfPrime prime)

/-- The residue 3 supplies the degree-three and degree-five Kummer generators at 31. -/
def certificate31 : RadixCertificate 1 where
  positive := by decide
  generator := 3
  nonzero := by decide
  units := by decide +kernel
  row := by decide +kernel
  cubic := by decide +kernel
  quintic := by decide +kernel

theorem admissible31 : DigitAsymptotic.Admissible 31 :=
  admissible_of_certificate certificate31

private theorem palette {p : Nat} (radix : DigitAsymptotic.Admissible p) (m N : Nat)
    (size : N ≤ p^(42*m+4)) :
    ∃ paint : Nat → Fin (DigitPalette.budget p (42*m+4) (10*m+1)),
      DigitPalette.ValidOn N paint := by
  obtain ⟨F, ch, odd, hc, ⟨E3⟩, ⟨E5⟩⟩ := radix
  letI := F
  letI := ch
  exact DigitPalette.comb_interval_palette odd hc E3 E5 m N size

theorem comb_palette_of_prime {n : Nat} (prime : PrimeResidues.IsPrime (30*n+1))
    (m N : Nat) (size : N ≤ (30*n+1)^(42*m+4)) :
    ∃ paint : Nat → Fin (DigitPalette.budget (30*n+1) (42*m+4) (10*m+1)),
      DigitPalette.ValidOn N paint := palette (admissible_of_prime prime) m N size

theorem comb_palette_31 (m N : Nat) (size : N ≤ 31^(42*m+4)) :
    ∃ paint : Nat → Fin (8^(42*m+4) * (1+(42*m+4)*30^2) * 31^(10*m+1)),
      DigitPalette.ValidOn N paint := palette admissible31 m N size

/-- A covering supply of certified integer moduli suffices for the growth bound. -/
theorem radixSupply_of_certificates {x₀ : Nat}
    (supply : ∀ x ≥ x₀, ∃ n, x ≤ 30*n+1 ∧ 30*n+1 ≤ 2*x ∧ Nonempty (RadixCertificate n)) :
    DigitAsymptotic.RadixSupply x₀ := by
  intro x hx
  obtain ⟨n, lo, hi, ⟨cert⟩⟩ := supply x hx
  exact ⟨_, lo, hi, admissible_of_certificate cert⟩

/-- Only a statement about the distribution of ordinary primes remains in this class. -/
theorem radixSupply_of_primes {x₀ : Nat}
    (supply : ∀ x ≥ x₀, ∃ n, x ≤ 30*n+1 ∧ 30*n+1 ≤ 2*x ∧ PrimeResidues.IsPrime (30*n+1)) :
    DigitAsymptotic.RadixSupply x₀ := by
  apply radixSupply_of_certificates
  intro x hx
  obtain ⟨n,lo,hi,hp⟩ := supply x hx
  exact ⟨n,lo,hi,⟨certificateOfPrime hp⟩⟩

theorem h_pow_le_of_primes {x₀ : Nat}
    (supply : ∀ x ≥ x₀, ∃ n, x ≤ 30*n+1 ∧ 30*n+1 ≤ 2*x ∧ PrimeResidues.IsPrime (30*n+1))
    (t N : Nat) (ht : 0<t) (large : DigitAsymptotic.threshold x₀ t ≤ N) :
    (Jsp158.h N)^(21*t) ≤ N^(5*t+21) :=
  DigitAsymptotic.h_pow_le (radixSupply_of_primes supply) t N ht large

#print axioms prime_fermat
#print axioms extensions
#print axioms certificateOfPrime
#print axioms admissible_of_prime
#print axioms comb_palette_of_prime
#print axioms radixSupply_of_primes
#print axioms h_pow_le_of_primes

#print axioms residueField
#print axioms admissible_of_certificate
#print axioms certificate31
#print axioms admissible31
#print axioms comb_palette_31
#print axioms radixSupply_of_certificates


end PathWeaverFormal.FinFieldInstances
