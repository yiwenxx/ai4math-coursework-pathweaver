import PathWeaverFormal.QuantitativePrimeProgression

/-!
# Unconditional growth bound `h(N) ≤ N^(5/21 + o(1))`

`DigitAsymptotic.h_pow_le` fixes the comb dimension `m = t` and lets the radix
`p` vary with `N`, which needs a Bertrand-type supply of primes `p ≡ 1 (mod 30)`
in every dyadic interval.  Here the roles are exchanged: the radix is a single
admissible prime `p > 16^(2t)` (supplied by `unbounded_admissible`) and the
dimension `m` is the least one with `N ≤ p^(42m+4)`.

Since consecutive dimensions `42m+4` have ratio tending to `1`, the minimal
choice loses nothing asymptotically, while the radix-independent factor
`8^D (D+1) ≤ 16^D` is absorbed by `16^(2t) < p`: it costs at most `p^(D/(2t))`
per palette, i.e. `p^(11 D)` after raising to the power `21t`.  The exponent
check is

  `11 (42k+46) + 21t (10k+13) ≤ (42k+4)(5t+21)`  for `k ≥ t+2`,

where `p^(42k+4) < N ≤ p^(42k+46)`.  No hypothesis on the distribution of
primes is needed.
-/

namespace PathWeaverFormal.UnconditionalGrowth

open DigitPalette

private theorem least_witness {P : Nat → Prop} (ex : ∃ n, P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hP⟩ := lower
      exact ih j hj hP
    · exact ⟨n, hn, fun j hj => Nat.le_of_not_gt (fun lt => lower ⟨j, lt, hj⟩)⟩

/-- The whole radix-independent overhead of the palette is at most `16^D`. -/
theorem budget_le (p D R : Nat) (hp : 0 < p) : budget p D R ≤ 16^D * p^(R+2) := by
  have sq : (p-1)^2 ≤ p^2 := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  have one : 1 ≤ p^2 := Nat.pow_pos hp
  have norm : 1 + D*(p-1)^2 ≤ (D+1)*p^2 := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_left D sq
    omega
  have two : D+1 ≤ 2^D := Nat.lt_two_pow_self
  calc
    budget p D R ≤ 8^D * ((D+1)*p^2) * p^R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ norm)
    _ ≤ 8^D * (2^D*p^2) * p^R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two))
    _ = (8^D * 2^D) * p^(R+2) := by rw [Nat.pow_add]; ac_rfl
    _ = 16^D * p^(R+2) := by rw [← Nat.mul_pow]

/-- Exponent bookkeeping for the minimal dimension `m = k+1`. -/
private theorem exponent {t k : Nat} (hk : t + 2 ≤ k) :
    11*(42*(k+1)+4) + (10*(k+1)+1+2)*(21*t) ≤ (42*k+4)*(5*t+21) := by
  have expand : (10*(k+1)+1+2)*(21*t) = 210*(k*t) + 273*t := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
      Nat.reduceMul, Nat.one_mul]
    omega
  have expand' : (42*k+4)*(5*t+21) = 210*(k*t) + 882*k + 20*t + 84 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
      Nat.reduceMul]
    omega
  rw [expand, expand']
  omega

/-- For one fixed admissible radix `p > 16^(2t)`, every `N > p^(42t+88)` satisfies
    `h(N)^(21t) ≤ N^(5t+21)`. -/
theorem h_pow_le_of_admissible {t p : Nat} (big : 16^(2*t) < p)
    (radix : DigitAsymptotic.Admissible p) (N : Nat) (large : p^(42*t+88) < N) :
    (Jsp158.h N)^(21*t) ≤ N^(5*t+21) := by
  have hp : 1 < p := by
    have := Nat.pow_pos (n := 2*t) (by decide : 0 < 16)
    omega
  -- the least dimension that covers [0,N)
  have covers : N ≤ p^(42*N+4) := calc
    N ≤ 2^N := Nat.le_of_lt Nat.lt_two_pow_self
    _ ≤ p^N := Nat.pow_le_pow_left hp _
    _ ≤ p^(42*N+4) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨m, fits, least⟩ :=
    least_witness (P := fun m => N ≤ p^(42*m+4)) ⟨N, covers⟩
  have hm : t + 3 ≤ m := by
    apply Nat.le_of_not_gt
    intro lt
    have : p^(42*m+4) ≤ p^(42*t+88) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have below : p^(42*k+4) < N :=
    Nat.lt_of_not_le (fun h => by have := least k h; omega)
  -- the comb palette at radix p and dimension k+1
  obtain ⟨F, ch, odd, hc, ⟨E3⟩, ⟨E5⟩⟩ := radix
  letI := F
  letI := ch
  obtain ⟨paint, valid⟩ := DigitPalette.comb_interval_palette odd hc E3 E5 (k+1) N fits
  have hN := Jsp158.h_le_of_validOn valid
  -- absorb the overhead into the fixed radix
  let D := 42*(k+1)+4
  let R := 10*(k+1)+1
  have overhead : (16^D)^(21*t) ≤ p^(11*D) := calc
    (16^D)^(21*t) = 16^(D*(21*t)) := (Nat.pow_mul ..).symm
    _ ≤ 16^(2*t*(11*D)) := Nat.pow_le_pow_right (by decide) (by
        have : D*(21*t) ≤ D*(22*t) := Nat.mul_le_mul_left _ (by omega)
        calc D*(21*t) ≤ D*(22*t) := this
          _ = (2*t*11)*D := by rw [Nat.mul_comm D]; congr 1; omega
          _ = 2*t*(11*D) := Nat.mul_assoc ..)
    _ = (16^(2*t))^(11*D) := Nat.pow_mul ..
    _ ≤ p^(11*D) := Nat.pow_le_pow_left (Nat.le_of_lt big) _
  calc
    (Jsp158.h N)^(21*t) ≤ (budget p D R)^(21*t) := Nat.pow_le_pow_left hN _
    _ ≤ (16^D * p^(R+2))^(21*t) := Nat.pow_le_pow_left (budget_le p D R (by omega)) _
    _ = (16^D)^(21*t) * p^((R+2)*(21*t)) := by rw [Nat.mul_pow, Nat.pow_mul p (R+2) (21*t)]
    _ ≤ p^(11*D) * p^((R+2)*(21*t)) := Nat.mul_le_mul_right _ overhead
    _ = p^(11*D + (R+2)*(21*t)) := (Nat.pow_add ..).symm
    _ ≤ p^((42*k+4)*(5*t+21)) := Nat.pow_le_pow_right (by omega) (exponent (by omega))
    _ = (p^(42*k+4))^(5*t+21) := Nat.pow_mul ..
    _ ≤ N^(5*t+21) := Nat.pow_le_pow_left (Nat.le_of_lt below) _

/-- **Unconditional** integer form of `h(N) ≤ N^(5/21 + o(1))`:
    for every accuracy `1/t` the bound `h(N)^(21t) ≤ N^(5t+21)` holds for all
    sufficiently large `N`, with no hypothesis on primes in short intervals. -/
theorem h_pow_le (t : Nat) :
    ∃ N₀, ∀ N, N₀ ≤ N → (Jsp158.h N)^(21*t) ≤ N^(5*t+21) := by
  obtain ⟨p, big, radix⟩ := PrimeProgression.unbounded_admissible (16^(2*t))
  exact ⟨p^(42*t+88) + 1, fun N large =>
    h_pow_le_of_admissible big radix N (by omega)⟩

/-- Integer form of the square-root logarithmic error. The constant is
    8 (radix size) times 56 (prime window) times 130 (dimension bound). -/
theorem h_pow_le_explicit {t N : Nat} (ht : 1 ≤ t) (large : 2^(58240*t^2) < N) :
    (Jsp158.h N)^(21*t) ≤ N^(5*t+21) := by
  have base : 64 ≤ 16^(2*t) :=
    Nat.le_trans (by decide : 64 ≤ 16^2) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨p,big,small,radix⟩ := QuantitativePrimeProgression.admissible_window base
  apply h_pow_le_of_admissible big radix N
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left small _) _
  apply Nat.lt_of_le_of_lt _ large
  have e : 16^(2*t) = 2^(8*t) := by
    rw [show 16=2^4 by decide,← Nat.pow_mul,show 4*(2*t)=8*t by omega]
  rw [e,← Nat.pow_mul,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_left (8*t*56) (by omega : 42*t+88 ≤ 130*t)
  rw [← Nat.mul_assoc (8*t) 56]
  apply Nat.le_trans h
  exact Nat.le_of_eq (by rw [Nat.pow_two]; grind only)

theorem h_pow_le_quadratic_threshold :
    ∃ A : Nat, 0<A ∧ ∀ t : Nat, 1≤t → ∀ N : Nat, 2^(A*t^2)<N →
      (Jsp158.h N)^(21*t) ≤ N^(5*t+21) :=
  ⟨58240,by decide,fun _ ht _ hN => h_pow_le_explicit ht hN⟩

#print axioms h_pow_le_explicit
#print axioms h_pow_le_quadratic_threshold
#print axioms budget_le
#print axioms h_pow_le_of_admissible
#print axioms h_pow_le

end PathWeaverFormal.UnconditionalGrowth
