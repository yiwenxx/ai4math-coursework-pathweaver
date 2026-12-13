import PathWeaverFormal.DigitPalette

namespace PathWeaverFormal

private theorem least_witness {P : Nat → Prop} (ex : ∃ n, P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hP⟩ := lower
      exact ih j hj hP
    · exact ⟨n, hn, fun j hj => Nat.le_of_not_gt (fun lt => lower ⟨j, lt, hj⟩)⟩

namespace Jsp158

/-- Palette feasibility, in exactly the array specification of the finite certificates. -/
def HasPalette (N C : Nat) : Prop :=
  ∃ colors : Array Nat, colors.size = N ∧ IsFourAPFree3 colors ∧ AllColorsBelow colors C

private theorem least_palette (N : Nat) :
    ∃ k, HasPalette N k ∧ ∀ j, HasPalette N j → k ≤ j := by
  apply least_witness
  let colors := Array.range N
  have sz : colors.size = N := by simp [colors]
  have entry (i : Nat) (hi : i < N) : getColor colors i = i := by
    simp [colors, getColor, hi, Array.getElem_range]
  refine ⟨N, colors, sz, ?_, ?_⟩
  · intro a d hd bound
    rw [sz] at bound
    rw [entry a (by omega), entry (a+d) (by omega), entry (a+2*d) (by omega),
      entry (a+3*d) bound]
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · intro i hi
    rw [sz] at hi
    rwa [entry i hi]

/-- Least palette size for [0,N), including the empty interval. -/
noncomputable def h (N : Nat) : Nat := Classical.choose (least_palette N)

theorem h_spec (N : Nat) : HasPalette N (h N) ∧ ∀ C, HasPalette N C → h N ≤ C :=
  Classical.choose_spec (least_palette N)

theorem h_le_of_validOn {N C : Nat} {paint : Nat → Fin C} (valid : DigitPalette.ValidOn N paint) :
    h N ≤ C := by
  apply (h_spec N).2
  let colors := Array.ofFn (fun i : Fin N => (paint i.val).val)
  have sz : colors.size = N := by simp [colors]
  have entry (i : Nat) (hi : i < N) : getColor colors i = (paint i).val := by
    simp [getColor, colors, hi]
  refine ⟨colors, sz, ?_, ?_⟩
  · intro a d hd bound
    rw [sz] at bound
    rw [entry a (by omega), entry (a+d) (by omega), entry (a+2*d) (by omega),
      entry (a+3*d) bound]
    exact valid a d hd bound
  · intro i hi
    rw [sz] at hi
    rw [entry i hi]
    exact (paint i).isLt

end Jsp158

namespace DigitAsymptotic

open Lean.Grind QuinticIterationEndToEnd DigitPalette

/-- All algebraic inputs required at one radix by the single-root comb. -/
def Admissible (p : Nat) : Prop :=
  ∃ F : Field (Fin p), letI := F
    IsCharP (Fin p) p ∧ p % 2 = 1 ∧ CharGt5 (Fin p) ∧
      Nonempty (CyclicExt (Fin p) 3) ∧ Nonempty (CyclicExt (Fin p) 5)

/-- A Bertrand-type supply of radices, including the two extension witnesses. -/
def RadixSupply (x₀ : Nat) : Prop :=
  ∀ x, x₀ ≤ x → ∃ p, x ≤ p ∧ p ≤ 2*x ∧ Admissible p

/-- For x = floor(N^(1/D)) ≥ 1 we use p ≤ 2(x+1) ≤ 4x.
    This factor collects everything independent of x in the resulting budget. -/
def overhead (D R : Nat) := 8^D * (D+1) * 4^(R+2)

def threshold (x₀ t : Nat) :=
  let D := 42*t+4
  let R := 10*t+1
  (max 1 (max x₀ (overhead D R)))^D

private theorem floor_root (N D : Nat) (pos : 0 < D) :
    ∃ x, x^D ≤ N ∧ N < (x+1)^D := by
  obtain ⟨x, upper, least⟩ := least_witness (P := fun x => N < (x+1)^D)
    ⟨N, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_pow pos)⟩
  refine ⟨x, ?_, upper⟩
  cases x with
  | zero => simp [Nat.zero_pow pos]
  | succ y =>
    exact Nat.le_of_not_gt (fun bad => (Nat.not_succ_le_self y) (least y bad))

private theorem budget_upper {p D R x : Nat} (hp : 0 < p) (bound : p ≤ 4*x) :
    budget p D R ≤ overhead D R * x^(R+2) := by
  have sq := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  have one : 1 ≤ p^2 := Nat.pow_pos hp
  have norm : 1 + D*(p-1)^2 ≤ (D+1)*p^2 := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_left D sq
    omega
  calc
    budget p D R ≤ 8^D * ((D+1)*p^2) * p^R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ norm)
    _ = (8^D * (D+1)) * p^(R+2) := by
      rw [Nat.pow_add]; ac_rfl
    _ ≤ (8^D * (D+1)) * (4*x)^(R+2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = overhead D R * x^(R+2) := by rw [Nat.mul_pow]; simp [overhead, Nat.mul_assoc]

/-- Explicit radix selection and natural-power bound on the actual comb budget.
    For accuracy 1/t take m=t and absorb the fixed overhead in one root digit. -/
theorem exists_comb_budget {x₀ : Nat} (supply : RadixSupply x₀) (t N : Nat)
    (ht : 0 < t) (large : threshold x₀ t ≤ N) :
    ∃ p, Admissible p ∧ N ≤ p^(42*t+4) ∧
      (budget p (42*t+4) (10*t+1))^(21*t) ≤ N^(5*t+21) := by
  let D := 42*t+4
  let R := 10*t+1
  have pos : 0 < D := by dsimp [D]; omega
  obtain ⟨x, lower, upper⟩ := floor_root N D pos
  have start : max 1 (max x₀ (overhead D R)) ≤ x := by
    apply Nat.le_of_not_gt
    intro lt
    change (max 1 (max x₀ (overhead D R)))^D ≤ N at large
    exact (Nat.not_le_of_lt upper) (Nat.le_trans (Nat.pow_le_pow_left lt D) large)
  have hx : 0 < x := by omega
  obtain ⟨p, lo, hi, good⟩ := supply (x+1) (by omega)
  refine ⟨p, good, Nat.le_trans (Nat.le_of_lt upper) (Nat.pow_le_pow_left lo D), ?_⟩
  have cost : budget p D R ≤ x^(R+3) := calc
    budget p D R ≤ overhead D R * x^(R+2) := budget_upper (by omega) (by omega)
    _ ≤ x * x^(R+2) := Nat.mul_le_mul_right _ (by omega)
    _ = x^(R+3) := by rw [Nat.pow_succ x (R+2), Nat.mul_comm]
  have exponent : (R+3)*(21*t) ≤ D*(5*t+21) := by
    simp only [D, R, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm, Nat.reduceMul]
    omega
  calc
    (budget p D R)^(21*t) ≤ (x^(R+3))^(21*t) := Nat.pow_le_pow_left cost _
    _ = x^((R+3)*(21*t)) := (Nat.pow_mul ..).symm
    _ ≤ x^(D*(5*t+21)) := Nat.pow_le_pow_right hx exponent
    _ = (x^D)^(5*t+21) := Nat.pow_mul ..
    _ ≤ N^(5*t+21) := Nat.pow_le_pow_left lower _

/-- Integer form of the single-root consequence h(N) ≤ N^(5/21 + o(1)). -/
theorem h_pow_le {x₀ : Nat} (supply : RadixSupply x₀) (t N : Nat)
    (ht : 0 < t) (large : threshold x₀ t ≤ N) :
    (Jsp158.h N)^(21*t) ≤ N^(5*t+21) := by
  obtain ⟨p, ⟨F, ch, odd, hc, ⟨E3⟩, ⟨E5⟩⟩, size, bound⟩ :=
    exists_comb_budget supply t N ht large
  letI := F
  letI := ch
  obtain ⟨paint, valid⟩ := comb_interval_palette odd hc E3 E5 t N size
  exact Nat.le_trans (Nat.pow_le_pow_left (Jsp158.h_le_of_validOn valid) _) bound

#print axioms Jsp158.h_spec
#print axioms Jsp158.h_le_of_validOn
#print axioms exists_comb_budget
#print axioms h_pow_le

end DigitAsymptotic
end PathWeaverFormal
