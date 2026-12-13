import PathWeaverFormal.EightDigitGuard

namespace PathWeaverFormal.MirrorDigitTransfer

open EightDigitGuard

private def phase (p e : Nat) : Nat :=
  if e = 0 then 0 else 2 - ((p - 1) / (2 * e)).log2 % 3

private theorem phase_spec {p e : Nat} (half : 2 * e < p) :
    DistancePhase p e (phase p e) := by
  by_cases zero : e = 0
  · exact Or.inl ⟨zero, by simp [phase, zero]⟩
  let q := (p - 1) / (2 * e)
  have den : 0 < 2 * e := by omega
  have pos : 1 ≤ q := (Nat.le_div_iff_mul_le den).2 (by omega)
  have lower := (Nat.le_div_iff_mul_le den).1 (Nat.log2_self_le (n := q) (by omega))
  have upper := (Nat.div_lt_iff_lt_mul den).1 (Nat.lt_log2_self (n := q))
  refine Or.inr ⟨q.log2, ?_, ?_, by simp [phase, zero, q]⟩
  · rw [Nat.pow_succ, Nat.mul_assoc]
    omega
  · rw [Nat.pow_succ, Nat.mul_assoc]
    omega

private def halfLabel (p e : Nat) : Fin 4 :=
  let r := phase p e
  ⟨if r = 2 then 2 + e % 2 else r, by
    have : phase p e ≤ 2 := by unfold phase; split <;> omega
    dsimp [r]
    split <;> omega⟩

/-- Four distance/parity labels on either side of the midpoint. -/
def digitLabel (p y : Nat) : Bool × Fin 4 :=
  (decide (2 * y < p), halfLabel p (min y (p - y)))

private theorem match_of_eq {p a b : Nat} (ha : 2 * a < p) (hb : 2 * b < p)
    (same : halfLabel p a = halfLabel p b) : MatchingDistances p a b := by
  have eq := congrArg Fin.val same
  change (if phase p a = 2 then 2 + a % 2 else phase p a) =
    (if phase p b = 2 then 2 + b % 2 else phase p b) at eq
  have bounded (e : Nat) : phase p e ≤ 2 := by unfold phase; split <;> omega
  have := bounded a
  have := bounded b
  split at eq <;> split at eq <;> rename_i h₁ h₂ <;>
    first | (exfalso; omega) |
      (have h : phase p a = phase p b := by omega
       exact ⟨_, phase_spec ha, h ▸ phase_spec hb, by omega⟩)

/-- A residue step between canonical representatives wraps at most once. -/
private def Step (p s a b : Nat) : Prop := a + s = b ∨ a + s = b + p

private theorem small_step_mirror {p s a b c d : Nat} (odd : p % 2 = 1)
    (small : 2 * s < p) (ha : a < p) (hb : b < p) (hc : c < p) (hd : d < p)
    (ab : Step p s a b) (bc : Step p s b c) (cd : Step p s c d)
    (outer : digitLabel p a = digitLabel p d) (inner : digitLabel p b = digitLabel p c) :
    a + c = b + b ∧ b + d = c + c := by
  have halves {x y : Nat} (h : digitLabel p x = digitLabel p y) :
      2 * x < p ↔ 2 * y < p := by
    simpa [digitLabel] using congrArg Prod.fst h
  have ad := halves outer
  have bi := halves inner
  have adLabel := congrArg Prod.snd outer
  have bcLabel := congrArg Prod.snd inner
  change halfLabel p (min a (p-a)) = halfLabel p (min d (p-d)) at adLabel
  change halfLabel p (min b (p-b)) = halfLabel p (min c (p-c)) at bcLabel
  unfold Step at ab bc cd
  by_cases lowA : 2 * a < p <;> by_cases lowB : 2 * b < p
  · omega
  · -- Low, high, high, low. Read the inner distances from right to left.
    have hab : a + s = b := by omega
    have hbc : b + s = c := by omega
    have hcd : c + s = d + p := by omega
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at adLabel
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at bcLabel
    have im := match_of_eq (by omega) (by omega) bcLabel.symm
    have om := match_of_eq (by omega) (by omega) adLabel.symm
    have e : p - b = (p - c) + s := by omega
    rw [e] at im
    exact (noOneCarryABBA odd (by omega) (by omega) (by omega) (by omega) im om).elim
  · -- High, low, low, high.
    have hab : a + s = b + p := by omega
    have hbc : b + s = c := by omega
    have hcd : c + s = d := by omega
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at adLabel
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at bcLabel
    have im := match_of_eq (by omega) (by omega) bcLabel
    have om := match_of_eq (by omega) (by omega) adLabel
    rw [← hbc] at im
    exact (noOneCarryABBA odd (by omega) (by omega) (by omega) (by omega) im om).elim
  · omega

private theorem step_of_mod {p s a : Nat} (ha : a < p) (hs : s < p) :
    Step p s a ((a+s) % p) := by
  unfold Step
  by_cases h : a+s < p
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ a+s), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Each constructor specifies the label equalities needed to lift all four
    positions. A consecutive triple alone only controls its three positions. -/
inductive FullSpanMatch (p a b c d : Nat) : Prop where
  | mirror : digitLabel p a = digitLabel p d → digitLabel p b = digitLabel p c →
      FullSpanMatch p a b c d
  | alternating : digitLabel p a = digitLabel p c → digitLabel p b = digitLabel p d →
      FullSpanMatch p a b c d
  | adjacentPairs : digitLabel p a = digitLabel p b → digitLabel p c = digitLabel p d →
      FullSpanMatch p a b c d
  | tripleABD : digitLabel p a = digitLabel p b → digitLabel p b = digitLabel p d →
      FullSpanMatch p a b c d
  | tripleACD : digitLabel p a = digitLabel p c → digitLabel p c = digitLabel p d →
      FullSpanMatch p a b c d

private theorem same_half {p x y : Nat} (h : digitLabel p x = digitLabel p y) :
    2*x < p ↔ 2*y < p := by
  simpa [digitLabel] using congrArg Prod.fst h

private def dist (p x : Nat) := min x (p-x)

private theorem same_half_label {p x y : Nat} (h : digitLabel p x = digitLabel p y) :
    halfLabel p (dist p x) = halfLabel p (dist p y) := congrArg Prod.snd h

/-- Once either endpoint reaches a quarter, its pair records parity. -/
private theorem quarter_parity {p x y : Nat} (odd : p % 2 = 1) (hx : x < p) (hy : y < p)
    (h : digitLabel p x = digitLabel p y) (big : p ≤ 4 * dist p x) : x % 2 = y % 2 := by
  have half := same_half h
  have bound (z : Nat) : 2 * dist p z < p := by unfold dist; omega
  let e := dist p x
  have hq : (p-1) / (2*e) = 1 := Nat.div_eq_of_lt_le (by have := bound x; dsimp [e]; omega)
    (by dsimp [e]; omega)
  have gate : phase p e = 2 := by
    simp [phase, show e ≠ 0 by dsimp [e]; omega, hq]
  have eq := congrArg Fin.val (same_half_label h)
  change (if phase p e = 2 then 2 + e%2 else phase p e) =
    (if phase p (dist p y) = 2 then 2 + (dist p y)%2 else phase p (dist p y)) at eq
  simp only [gate, ↓reduceIte] at eq
  have boundY : phase p (dist p y) ≤ 2 := by unfold phase; split <;> omega
  split at eq
  · dsimp [e, dist] at eq
    omega
  · omega

/-- A two- to three-fold increase in positive distance crosses one or two
    dyadic boundaries. Equal phases would require a multiple of three. -/
private theorem ratio_excluded {p u v : Nat} (pos : 0 < u) (lo : 2*u ≤ v) (hi : v ≤ 3*u)
    (matched : MatchingDistances p u v) : False := by
  obtain ⟨r, hu, hv, _⟩ := matched
  rcases hu with ⟨_, _⟩ | ⟨n, hn, hn', rn⟩
  · omega
  rcases hv with ⟨_, _⟩ | ⟨m, hm, hm', rm⟩
  · omega
  have lower : m < n := by
    apply Nat.lt_of_not_ge
    intro h
    have pw : 2^(n+2) ≤ (2:Nat)^(m+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have chain := Nat.mul_le_mul_right u pw
    rw [Nat.pow_succ 2 (m+1), Nat.mul_assoc] at chain
    have := Nat.mul_le_mul_left (2^(m+1)) lo
    omega
  have upper : n < m+3 := by
    apply Nat.lt_of_not_ge
    intro h
    have pw : (2:Nat)^(m+4) ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have chain := Nat.mul_le_mul_right u pw
    rw [show m+4 = (m+2)+2 by omega, Nat.pow_add, Nat.mul_assoc] at chain
    have := Nat.mul_le_mul_left (2^(m+2)) (show v ≤ 2^2*u by omega)
    omega
  omega

/-- Three equal labels either record one parity or all lie within the same
    outer quarter. The third pair matters when its endpoints skip a term. -/
private theorem triple_quarters {p x y z : Nat} (odd : p % 2 = 1)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (xy : digitLabel p x = digitLabel p y) (yz : digitLabel p y = digitLabel p z) :
    (x%2 = y%2 ∧ y%2 = z%2) ∨ (4*x < p ∧ 4*y < p ∧ 4*z < p) ∨
    (3*p < 4*x ∧ 3*p < 4*y ∧ 3*p < 4*z) := by
  have xz := xy.trans yz
  by_cases bx : p ≤ 4 * dist p x
  · have l := quarter_parity odd hx hy xy bx
    have r := quarter_parity odd hx hz xz bx
    exact Or.inl ⟨l, l.symm.trans r⟩
  by_cases by' : p ≤ 4 * dist p y
  · exact Or.inl ⟨(quarter_parity odd hy hx xy.symm by').symm, quarter_parity odd hy hz yz by'⟩
  by_cases bz : p ≤ 4 * dist p z
  · have l := quarter_parity odd hz hx xz.symm bz
    have r := quarter_parity odd hz hy yz.symm bz
    exact Or.inl ⟨l.symm.trans r, r.symm⟩
  have hxy := same_half xy
  have hyz := same_half yz
  unfold dist at bx by' bz
  omega

private theorem small_adjacent_pairs {p s a b c d : Nat} (odd : p % 2 = 1)
    (small : 2*s < p) (ha : a < p) (hb : b < p) (hc : c < p) (hd : d < p)
    (ab : Step p s a b) (bc : Step p s b c) (cd : Step p s c d)
    (left : digitLabel p a = digitLabel p b) (right : digitLabel p c = digitLabel p d) :
    a+c = b+b ∧ b+d = c+c := by
  have hl := same_half left
  have hr := same_half right
  unfold Step at ab bc cd
  by_cases middle : b+s = c
  · omega
  -- Only the middle step wraps. The larger of p-b and c is in [s/2,s].
  have first := same_half_label left.symm
  have last := same_half_label right
  unfold dist at first last
  rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at first
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at last
  by_cases cmp : c ≤ p-b
  · exact (ratio_excluded (by omega) (by omega) (by omega)
      (match_of_eq (by omega) (by omega) first)).elim
  · exact (ratio_excluded (by omega) (by omega) (by omega)
      (match_of_eq (by omega) (by omega) last)).elim

private theorem small_full_span {p s a b c d : Nat} (odd : p % 2 = 1)
    (small : 2*s < p) (ha : a < p) (hb : b < p) (hc : c < p) (hd : d < p)
    (ab : Step p s a b) (bc : Step p s b c) (cd : Step p s c d)
    (pattern : FullSpanMatch p a b c d) : a+c = b+b ∧ b+d = c+c := by
  cases pattern with
  | mirror outer inner => exact small_step_mirror odd small ha hb hc hd ab bc cd outer inner
  | adjacentPairs left right => exact small_adjacent_pairs odd small ha hb hc hd ab bc cd left right
  | alternating even oddPos =>
    have ac := same_half even
    have bd := same_half oddPos
    unfold Step at ab bc cd
    by_cases lowA : 2*a < p <;> by_cases lowB : 2*b < p
    · omega
    · have e₁ : a+s = b := by omega
      have e₂ : b+s = c+p := by omega
      have e₃ : c+s = d := by omega
      clear ab bc cd
      have large : p ≤ 4*dist p a ∨ p ≤ 4*dist p b := by unfold dist; omega
      rcases large with h | h
      · have := quarter_parity odd ha hc even h
        omega
      · have := quarter_parity odd hb hd oddPos h
        omega
    · have e₁ : a+s = b+p := by omega
      have e₂ : b+s = c := by omega
      have e₃ : c+s = d+p := by omega
      clear ab bc cd
      have large : p ≤ 4*dist p b ∨ p ≤ 4*dist p c := by unfold dist; omega
      rcases large with h | h
      · have := quarter_parity odd hb hd oddPos h
        omega
      · have := quarter_parity odd hc ha even.symm h
        omega
    · omega
  | tripleABD first last =>
    have h₁ := same_half first
    have h₂ := same_half last
    unfold Step at ab bc cd
    have adj : a+s = b := by omega
    by_cases noWrap : b+2*s = d
    · omega
    have gap : b+2*s = d+p := by omega
    clear ab bc cd h₁ h₂ noWrap
    have qs := triple_quarters odd ha hb hd first last
    rcases qs with hp | low | high <;> omega
  | tripleACD first last =>
    have h₁ := same_half first
    have h₂ := same_half last
    unfold Step at ab bc cd
    have adj : c+s = d := by omega
    by_cases noWrap : a+2*s = c
    · omega
    have gap : a+2*s = c+p := by omega
    clear ab bc cd h₁ h₂ noWrap
    have qs := triple_quarters odd ha hc hd first last
    rcases qs with hp | low | high <;> omega

private theorem reverse_match {p a b c d : Nat} (h : FullSpanMatch p a b c d) :
    FullSpanMatch p d c b a := by
  cases h with
  | mirror u v => exact .mirror u.symm v.symm
  | alternating u v => exact .alternating v.symm u.symm
  | adjacentPairs u v => exact .adjacentPairs v.symm u.symm
  | tripleABD u v => exact .tripleACD v.symm u.symm
  | tripleACD u v => exact .tripleABD v.symm u.symm

/-- ABAB, AABB, ABBA, and either gapped triple lift the whole modular window
    to equal (possibly negative) increments in canonical representatives. -/
theorem fullSpan_digit {p s a b c d : Nat} (odd : p % 2 = 1) (ha : a < p) (hs : s < p)
    (ab : (a+s) % p = b) (bc : (b+s) % p = c) (cd : (c+s) % p = d)
    (pattern : FullSpanMatch p a b c d) : a+c = b+b ∧ b+d = c+c := by
  have pos : 0 < p := by omega
  have hb := ab ▸ Nat.mod_lt (a+s) pos
  have hc := bc ▸ Nat.mod_lt (b+s) pos
  have hd := cd ▸ Nat.mod_lt (c+s) pos
  have h₁ := ab ▸ step_of_mod ha hs
  have h₂ := bc ▸ step_of_mod hb hs
  have h₃ := cd ▸ step_of_mod hc hs
  by_cases small : 2*s < p
  · exact small_full_span odd small ha hb hc hd h₁ h₂ h₃ pattern
  · have rev {x y : Nat} (h : Step p s x y) : Step p (p-s) y x := by
      unfold Step at *
      omega
    have := small_full_span odd (by omega) hd hc hb ha (rev h₃) (rev h₂) (rev h₁)
      (reverse_match pattern)
    omega

/-- Canonical digits of a modular ABBA window form an ordinary (possibly
    decreasing or constant) arithmetic progression. -/
theorem mirror_digit {p s a b c d : Nat} (odd : p % 2 = 1) (ha : a < p) (hs : s < p)
    (ab : (a+s) % p = b) (bc : (b+s) % p = c) (cd : (c+s) % p = d)
    (outer : digitLabel p a = digitLabel p d) (inner : digitLabel p b = digitLabel p c) :
    a + c = b + b ∧ b + d = c + c := by
  exact fullSpan_digit odd ha hs ab bc cd (.mirror outer inner)

/-- Three consecutive equal labels force the midpoint identity on their span. -/
theorem triple_digit {p s a b c : Nat} (odd : p % 2 = 1) (ha : a < p) (hs : s < p)
    (ab : (a+s) % p = b) (bc : (b+s) % p = c)
    (left : digitLabel p a = digitLabel p b) (right : digitLabel p b = digitLabel p c) :
    a+c = b+b := by
  have pos : 0 < p := by omega
  have hb := ab ▸ Nat.mod_lt (a+s) pos
  have hc := bc ▸ Nat.mod_lt (b+s) pos
  have h₁ := ab ▸ step_of_mod ha hs
  have h₂ := bc ▸ step_of_mod hb hs
  have l := same_half left
  have r := same_half right
  unfold Step at h₁ h₂
  omega

/-- Digit zero is the units place. -/
def digit (p : Nat) : Nat → Nat → Nat
  | 0, x => x % p
  | i+1, x => digit p i (x / p)

private theorem quotient_midpoint {p a b c : Nat} (pos : 0 < p)
    (whole : a + c = b + b) (units : a % p + c % p = b % p + b % p) :
    a/p + c/p = b/p + b/p := by
  apply Nat.mul_left_cancel pos
  rw [Nat.mul_add, Nat.mul_add]
  have := Nat.mod_add_div a p
  have := Nat.mod_add_div b p
  have := Nat.mod_add_div c p
  omega

/-- Peel digits while their label matches force both midpoint identities.
    The constructor of FullSpanMatch may vary from one digit to the next. -/
theorem fullSpan_digits_lift {p : Nat} (odd : p % 2 = 1) (i : Nat) {a b c d : Nat}
    (asc : a ≤ b) (mid₁ : a + c = b + b) (mid₂ : b + d = c + c)
    (pattern : ∀ j ≤ i, FullSpanMatch p (digit p j a) (digit p j b) (digit p j c) (digit p j d)) :
    digit p i a + digit p i c = digit p i b + digit p i b ∧
    digit p i b + digit p i d = digit p i c + digit p i c := by
  induction i generalizing a b c d with
  | _ =>
    have pos : 0 < p := by omega
    let s := b-a
    have residue {x y : Nat} (h : x+s = y) : (x%p + s%p) % p = y%p := by
      rw [← Nat.add_mod, h]
    have units := fullSpan_digit odd (Nat.mod_lt a pos) (Nat.mod_lt s pos)
      (residue (x := a) (y := b) (by dsimp [s]; omega))
      (residue (x := b) (y := c) (by dsimp [s]; omega))
      (residue (x := c) (y := d) (by dsimp [s]; omega))
      (pattern 0 (Nat.zero_le _))
    first
    | exact units
    | rename_i j ih
      exact ih (Nat.div_le_div_right asc) (quotient_midpoint pos mid₁ units.1)
        (quotient_midpoint pos mid₂ units.2)
        (fun k hk => pattern (k+1) (by omega))

/-- If the first i+1 digits have mirrored guard labels on an integer AP,
    digit i has equal signed increments. The proof peels the units place:
    equality of residue increments makes the quotients another integer AP. -/
theorem mirror_digits_lift {p : Nat} (odd : p % 2 = 1) (i : Nat) {a b c d : Nat}
    (asc : a ≤ b) (mid₁ : a + c = b + b) (mid₂ : b + d = c + c)
    (outer : ∀ j ≤ i, digitLabel p (digit p j a) = digitLabel p (digit p j d))
    (inner : ∀ j ≤ i, digitLabel p (digit p j b) = digitLabel p (digit p j c)) :
    digit p i a + digit p i c = digit p i b + digit p i b ∧
    digit p i b + digit p i d = digit p i c + digit p i c := by
  exact fullSpan_digits_lift odd i asc mid₁ mid₂ (fun j hj => .mirror (outer j hj) (inner j hj))

/-- A triple at positions 0,1,2 or 1,2,3 only requires lifting that
    three-term subprogression. No label on a fourth term is assumed. -/
theorem triple_digits_lift {p : Nat} (odd : p % 2 = 1) (i : Nat) {a b c : Nat}
    (asc : a ≤ b) (mid : a+c = b+b)
    (left : ∀ j ≤ i, digitLabel p (digit p j a) = digitLabel p (digit p j b))
    (right : ∀ j ≤ i, digitLabel p (digit p j b) = digitLabel p (digit p j c)) :
    digit p i a + digit p i c = digit p i b + digit p i b := by
  induction i generalizing a b c with
  | _ =>
    have pos : 0 < p := by omega
    let s := b-a
    have residue {x y : Nat} (h : x+s = y) : (x%p + s%p) % p = y%p := by
      rw [← Nat.add_mod, h]
    have units := triple_digit odd (Nat.mod_lt a pos) (Nat.mod_lt s pos)
      (residue (x := a) (y := b) (by dsimp [s]; omega))
      (residue (x := b) (y := c) (by dsimp [s]; omega))
      (left 0 (Nat.zero_le _)) (right 0 (Nat.zero_le _))
    first
    | exact units
    | rename_i j ih
      exact ih (Nat.div_le_div_right asc) (quotient_midpoint pos mid units)
        (fun k hk => left (k+1) (by omega)) (fun k hk => right (k+1) (by omega))

/-- Single-digit ABAB specialization of the full-span theorem. -/
theorem alternating_digit {p s a b c d : Nat} (odd : p % 2 = 1) (ha : a < p) (hs : s < p)
    (ab : (a+s) % p = b) (bc : (b+s) % p = c) (cd : (c+s) % p = d)
    (ac : digitLabel p a = digitLabel p c) (bd : digitLabel p b = digitLabel p d) :
    a+c = b+b ∧ b+d = c+c :=
  fullSpan_digit odd ha hs ab bc cd (.alternating ac bd)

/-- ABAB labels through position i force equal signed increments in digit i. -/
theorem alternating_digits_lift {p : Nat} (odd : p % 2 = 1) (i : Nat) {a b c d : Nat}
    (asc : a ≤ b) (mid₁ : a+c = b+b) (mid₂ : b+d = c+c)
    (ac : ∀ j ≤ i, digitLabel p (digit p j a) = digitLabel p (digit p j c))
    (bd : ∀ j ≤ i, digitLabel p (digit p j b) = digitLabel p (digit p j d)) :
    digit p i a + digit p i c = digit p i b + digit p i b ∧
    digit p i b + digit p i d = digit p i c + digit p i c :=
  fullSpan_digits_lift odd i asc mid₁ mid₂ (fun j hj => .alternating (ac j hj) (bd j hj))

#print axioms alternating_digit
#print axioms alternating_digits_lift
#print axioms fullSpan_digit
#print axioms fullSpan_digits_lift
#print axioms triple_digit
#print axioms triple_digits_lift
#print axioms mirror_digit
#print axioms mirror_digits_lift

end PathWeaverFormal.MirrorDigitTransfer
