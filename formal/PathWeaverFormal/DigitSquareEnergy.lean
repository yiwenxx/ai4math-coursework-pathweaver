import PathWeaverFormal.MirrorDigitTransfer
import PathWeaverFormal.QuinticIterationEndToEnd
import PathWeaverFormal.WindowEnergySecant

namespace PathWeaverFormal.DigitSquareEnergy

open MirrorDigitTransfer Lean.Grind QuinticIterationEndToEnd

/-- Sum over the D canonical digit positions, starting at the units place. -/
private def squares : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | D+1, v => squares D v + (v D)^2

private def coord (p x i : Nat) : Int := digit p i x

def energy (p D x : Nat) : Int := squares D (coord p x)

/-- The manuscript uses the field table as the auxiliary component. With
    a constant auxiliary component this is just the guard and squared norm. -/
def color {α : Type} (p D : Nat) (aux : Nat → α) (x : Nat) :=
  ((fun i : Fin D => digitLabel p (digit p i x)), energy p D x, aux x)

def AtMostTwo {α : Type} (a b c d : α) : Prop :=
  ∃ u v, (a=u ∨ a=v) ∧ (b=u ∨ b=v) ∧ (c=u ∨ c=v) ∧ (d=u ∨ d=v)

private theorem digits_ext {p : Nat} (hp : 0 < p) (D : Nat) {x y : Nat}
    (hx : x < p^D) (hy : y < p^D) (eq : ∀ i < D, digit p i x = digit p i y) : x = y := by
  induction D generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hx hy
    have top := ih ((Nat.div_lt_iff_lt_mul hp).2 hx) ((Nat.div_lt_iff_lt_mul hp).2 hy)
      (fun i hi => eq (i+1) (by omega))
    have low : x%p = y%p := eq 0 (by omega)
    have dx := Nat.mod_add_div x p
    rw [low, top] at dx
    exact dx.symm.trans (Nat.mod_add_div y p)

private theorem squares_nonneg (v : Nat → Int) (D : Nat) : 0 ≤ squares D v := by
  induction D with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg ih (Int.sq_nonneg _)

private theorem squares_zero {v : Nat → Int} {D : Nat} (zero : squares D v = 0) :
    ∀ i < D, v i = 0 := by
  induction D with
  | zero => omega
  | succ n ih =>
    change squares n v + (v n)^2 = 0 at zero
    have := squares_nonneg v n
    have := Int.sq_nonneg (v n)
    intro i hi
    by_cases lt : i < n
    · exact ih (by omega) i lt
    · have sq : v n * v n = 0 := by rw [← Semiring.pow_two]; omega
      have atN := (Int.mul_eq_zero.mp sq).elim id id
      rwa [show i = n by omega]

private theorem direction_positive {p D a b : Nat} (hp : 0 < p)
    (inc : a < b) (bound : b < p^D) :
    0 < squares D (fun i => coord p b i - coord p a i) := by
  let h := fun i => coord p b i - coord p a i
  have nonneg := squares_nonneg h D
  change 0 < squares D h
  apply Classical.byContradiction
  intro hz
  have all := squares_zero (v := h) (show squares D h = 0 by omega)
  have eq := digits_ext hp D (Nat.lt_trans inc bound) bound (fun i hi => by
    have := all i hi
    dsimp [h, coord] at this
    omega)
  omega

/-- The second difference of the squared norm is twice the squared step.
    The one-coordinate identity is the manuscript's consecutive-secant case. -/
private theorem curvature (D : Nat) (u v w h : Nat → Int)
    (line : ∀ i < D, v i = u i + h i ∧ w i = v i + h i) :
    squares D u + squares D w = 2*squares D v + 2*squares D h := by
  induction D with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i hi => line i (by omega))
    obtain ⟨vEq,wEq⟩ := line n (by omega)
    have sec := WindowEnergySecant.squareSecantDifference (u n) (h n) 0 1 1 2
    have at2 : u n + 2*h n = w n := by omega
    simp only [Int.zero_mul, Int.add_zero, Int.one_mul, ← vEq, at2] at sec
    simp only [squares]
    omega

private theorem guard_eq {α : Type} {p D x y : Nat} {aux : Nat → α}
    (h : color p D aux x = color p D aux y) {j : Nat} (hj : j < D) :
    digitLabel p (digit p j x) = digitLabel p (digit p j y) :=
  congrFun (congrArg Prod.fst h) ⟨j,hj⟩

private theorem energy_eq {α : Type} {p D x y : Nat} {aux : Nat → α}
    (h : color p D aux x = color p D aux y) : energy p D x = energy p D y :=
  congrArg (fun t => t.2.1) h

private theorem no_consecutive {α : Type} {p D a b c : Nat} {aux : Nat → α}
    (odd : p%2 = 1) (inc : a < b) (mid : a+c = b+b) (bound : c < p^D)
    (ab : color p D aux a = color p D aux b) (bc : color p D aux b = color p D aux c) : False := by
  let h := fun i => coord p b i - coord p a i
  have bend := curvature D (coord p a) (coord p b) (coord p c) h (fun i hi => by
    have lift := triple_digits_lift odd i (Nat.le_of_lt inc) mid
      (fun j hj => guard_eq ab (by omega)) (fun j hj => guard_eq bc (by omega))
    dsimp [coord, h]
    omega)
  have pos := direction_positive (by omega : 0 < p) inc (by omega : b < p^D)
  change energy p D a + energy p D c = 2*energy p D b + 2*squares D h at bend
  change 0 < squares D h at pos
  have := energy_eq ab
  have := energy_eq bc
  omega

/-- Non-mirror equalities whose repeated positions span the whole window. -/
private def OffCenter {α : Type} (a b c d : α) : Prop :=
  (a=c ∧ b=d) ∨ (a=b ∧ c=d) ∨ (a=b ∧ b=d) ∨ (a=c ∧ c=d)

private theorem offCenter_map {α β : Type} {a b c d : α} (f : α → β)
    (h : OffCenter a b c d) : OffCenter (f a) (f b) (f c) (f d) := by
  unfold OffCenter at *
  grind only

private theorem no_offCenter {α : Type} {p D a b c d : Nat} {aux : Nat → α}
    (odd : p%2 = 1) (inc : a < b) (m₁ : a+c = b+b) (m₂ : b+d = c+c) (bound : d < p^D)
    (bad : OffCenter (color p D aux a) (color p D aux b) (color p D aux c) (color p D aux d)) :
    False := by
  have line (i : Nat) (hi : i < D) := fullSpan_digits_lift odd i (Nat.le_of_lt inc) m₁ m₂
    (fun j hj => by
      have atDigit := offCenter_map (fun t => t.1 (⟨j, by omega⟩ : Fin D)) bad
      rcases atDigit with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
      · exact .alternating l r
      · exact .adjacentPairs l r
      · exact .tripleABD l r
      · exact .tripleACD l r)
  let h := fun i => coord p b i - coord p a i
  have bend₁ := curvature D (coord p a) (coord p b) (coord p c) h (fun i hi => by
    obtain ⟨l,_⟩ := line i hi
    dsimp [coord, h]; omega)
  have bend₂ := curvature D (coord p b) (coord p c) (coord p d) h (fun i hi => by
    obtain ⟨l,r⟩ := line i hi
    dsimp [coord, h]; omega)
  change energy p D a + energy p D c = 2*energy p D b + 2*squares D h at bend₁
  change energy p D b + energy p D d = 2*energy p D c + 2*squares D h at bend₂
  have pos := direction_positive (by omega : 0 < p) inc (by omega : b < p^D)
  change 0 < squares D h at pos
  have eqs : OffCenter (energy p D a) (energy p D b) (energy p D c) (energy p D d) :=
    offCenter_map (fun t => t.2.1) bad
  unfold OffCenter at eqs
  omega

/-- In the D-digit interval, any two-color nonconstant four-term AP in the
    guard and squared-norm coloring (with any auxiliary color) is exactly ABBA. -/
theorem two_colors_force_mirror {α : Type} {p D a b c d : Nat} (aux : Nat → α)
    (odd : p%2 = 1) (inc : a < b) (m₁ : a+c = b+b) (m₂ : b+d = c+c) (bound : d < p^D)
    (two : AtMostTwo (color p D aux a) (color p D aux b) (color p D aux c) (color p D aux d)) :
    color p D aux a = color p D aux d ∧ color p D aux b = color p D aux c ∧
    color p D aux a ≠ color p D aux b := by
  have left := no_consecutive (D := D) (aux := aux) odd inc m₁ (by omega : c < p^D)
  have right := no_consecutive (D := D) (aux := aux) odd (by omega : b < c) m₂ bound
  have other := no_offCenter (aux := aux) odd inc m₁ m₂ bound
  unfold OffCenter at other
  obtain ⟨u,v,ha,hb,hc,hd⟩ := two
  grind only

attribute [local instance] Semiring.natCast

def fieldDigits (k : Type) [Field k] (p D x : Nat) (i : Fin D) : k :=
  (digit p i.val x : k)

private theorem digit_lt {p : Nat} (pos : 0 < p) (i x : Nat) : digit p i x < p := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ pos
  | succ i ih => exact ih (x/p)

/-- Inclusive bounds on the actual integer energy used by the tuple coloring. -/
theorem energy_bounds {p : Nat} (hp : 0 < p) (D x : Nat) :
    0 ≤ energy p D x ∧ energy p D x ≤ (D * (p-1)^2 : Nat) := by
  refine ⟨squares_nonneg _ _, ?_⟩
  induction D with
  | zero => simp [energy, squares]
  | succ n ih =>
    have sq := Nat.pow_le_pow_left (show digit p n x ≤ p-1 by have := digit_lt hp n x; omega) 2
    change energy p n x + ((digit p n x : Nat) : Int)^2 ≤ _
    rw [Nat.succ_mul, Int.natCast_add, ← Int.natCast_pow]
    exact Int.add_le_add ih (Int.ofNat_le.mpr sq)

private theorem cast_mid {k : Type} [Field k] {a b c : Nat} (h : a+c = b+b) :
    (a : k) + (c : k) = (b : k) + (b : k) := by
  rw [← Semiring.natCast_add, ← Semiring.natCast_add, h]

/-- Recenter four affine points at parameters -3,-1,1,3 as required by
    SeparatesVec. Equality of both table pairs forces the original step to vanish. -/
private theorem separated_line {k : Type} [Field k] {D R : Nat}
    {f : (Fin D → k) → Fin R → k} (sep : SeparatesVec D R k f) (two : (2:k) ≠ 0)
    {a b c d : Fin D → k} (mid₁ : ∀ i, a i + c i = b i + b i)
    (mid₂ : ∀ i, b i + d i = c i + c i) (outer : f a = f d) (inner : f b = f c) : a = b := by
  let h := fun i => (b i - a i) * (2:k)⁻¹
  let x := fun i => a i + 3*h i
  have twice (i) : 2*h i = b i - a i := by
    have inv := Field.mul_inv_cancel two
    dsimp [h]
    calc
      _ = (2 * (2:k)⁻¹) * (b i - a i) := by grind only
      _ = _ := by rw [inv]; grind only
  have reflected : QuinticLift.mirrors (fun j => f (fun i => x i + j*h i)) := by
    have A : (fun i => x i + (-3)*h i) = a := by funext i; dsimp [x]; grind only
    have B : (fun i => x i + (-1)*h i) = b := by
      funext i; have := twice i; dsimp [x]; grind only
    have C : (fun i => x i + 1*h i) = c := by
      funext i; have := twice i; have := mid₁ i; dsimp [x]; grind only
    have E : (fun i => x i + 3*h i) = d := by
      funext i; have := twice i; have := mid₁ i; have := mid₂ i; dsimp [x]; grind only
    exact ⟨by simpa only [A,E] using (show f a = f d from outer),
           by simpa only [B,C] using (show f b = f c from inner)⟩
  have zero := sep x h reflected
  funext i
  have hi : h i = 0 := congrFun zero i
  have eq := twice i
  rw [hi] at eq
  grind only

/-- Appending any centered ABBA-separating table in characteristic p
    yields at least three colors on each proper AP in [0,p^D). -/
theorem interval_three_colors {k : Type} [Field k] {p D R : Nat} [IsCharP k p]
    (odd : p%2 = 1) (two : (2:k) ≠ 0) {f : (Fin D → k) → Fin R → k}
    (sep : SeparatesVec D R k f) {a b c d : Nat} (inc : a < b) (m₁ : a+c = b+b)
    (m₂ : b+d = c+c) (bound : d < p^D) :
    let paint := color p D (fun x => f (fieldDigits k p D x))
    ¬ AtMostTwo (paint a) (paint b) (paint c) (paint d) := by
  dsimp only
  intro bad
  let aux := fun x => f (fieldDigits k p D x)
  obtain ⟨outer,inner,_⟩ := two_colors_force_mirror aux odd inc m₁ m₂ bound bad
  have mid (i : Fin D) := mirror_digits_lift odd i.val (Nat.le_of_lt inc) m₁ m₂
    (fun j hj => guard_eq outer (Nat.lt_of_le_of_lt hj i.isLt))
    (fun j hj => guard_eq inner (Nat.lt_of_le_of_lt hj i.isLt))
  have equal : fieldDigits k p D a = fieldDigits k p D b :=
    separated_line sep two (fun i => cast_mid (mid i).1) (fun i => cast_mid (mid i).2)
      (congrArg (fun t => t.2.2) outer) (congrArg (fun t => t.2.2) inner)
  have pos : 0 < p := by omega
  have same := digits_ext pos D (by omega : a < p^D) (by omega : b < p^D) (fun i hi =>
    (IsCharP.natCast_eq_iff_of_lt (α := k) p (digit_lt pos i a) (digit_lt pos i b)).mp
      (congrFun equal ⟨i,hi⟩))
  omega

/-- The manuscript's single-root comb instance. Extension data and characteristic
    are parameters of the construction. The conclusion is finite-interval legality. -/
theorem comb_interval_three_colors {k : Type} [Field k] {p : Nat} [IsCharP k p]
    (odd : p%2 = 1) (hc : CharGt5 k) (E3 : CyclicExt k 3) (E5 : CyclicExt k 5) (m : Nat) :
    ∃ f : (Fin (42*m+4) → k) → Fin (10*m+1) → k,
      ∀ a b c d : Nat, a < b → a+c = b+b → b+d = c+c → d < p^(42*m+4) →
        let paint := color p (42*m+4) (fun x => f (fieldDigits k p (42*m+4) x))
        ¬ AtMostTwo (paint a) (paint b) (paint c) (paint d) := by
  obtain ⟨f,sep⟩ := quintic_comb_family E3 E5 hc m
  exact ⟨f, fun _ _ _ _ inc mid₁ mid₂ bound =>
    interval_three_colors odd hc.two_ne_zero sep inc mid₁ mid₂ bound⟩

#print axioms two_colors_force_mirror
#print axioms energy_bounds
#print axioms interval_three_colors
#print axioms comb_interval_three_colors

end PathWeaverFormal.DigitSquareEnergy


