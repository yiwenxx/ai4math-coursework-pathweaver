import PathWeaverFormal.DigitSquareEnergy
import PathWeaverFormal.Jsp158Coloring

namespace PathWeaverFormal.DigitPalette

open Lean.Grind DigitSquareEnergy QuinticIterationEndToEnd Jsp158

/-- The single-root comb palette in the eight-label proposition. -/
def budget (p D R : Nat) := 8^D * (1 + D*(p-1)^2) * p^R

def join {A B : Nat} (hi : Fin A) (lo : Fin B) : Fin (A*B) :=
  ⟨lo.val + hi.val*B, calc
    _ < B + hi.val*B := Nat.add_lt_add_right lo.isLt _
    _ = (hi.val+1)*B := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ A*B := Nat.mul_le_mul_right B hi.isLt⟩

theorem join_inj {A B : Nat} {h h' : Fin A} {l l' : Fin B}
    (eq : join h l = join h' l') : h = h' ∧ l = l' := by
  have pos := Nat.zero_lt_of_lt l.isLt
  have low := congrArg (fun x : Fin (A*B) => x.val % B) eq
  have high := congrArg (fun x : Fin (A*B) => x.val / B) eq
  constructor
  · apply Fin.ext
    simpa [join, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt l.isLt,
      Nat.div_eq_of_lt l'.isLt] using high
  · apply Fin.ext
    simpa [join, Nat.mod_eq_of_lt l.isLt, Nat.mod_eq_of_lt l'.isLt] using low

/-- Pack a fixed-width word least significant coordinate first, including the empty word. -/
def word {b : Nat} : (n : Nat) → (Fin n → Fin b) → Fin (b^n)
  | 0, _ => ⟨0, by simp⟩
  | n+1, v => Fin.cast (Nat.pow_succ b n).symm (join (word n (fun i => v i.succ)) (v 0))

theorem word_inj {b : Nat} (n : Nat) {u v : Fin n → Fin b}
    (eq : word n u = word n v) : u = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have parts := join_inj (h := word n (fun i => u i.succ)) (h' := word n (fun i => v i.succ))
      (l := u 0) (l' := v 0) (Fin.ext (congrArg Fin.val eq))
    have tail := ih parts.1
    funext i
    exact Fin.cases parts.2 (congrFun tail) i

private def labelIndex (label : Bool × Fin 4) : Fin 8 :=
  join (if label.1 then (1 : Fin 2) else 0) label.2

private theorem labelIndex_inj {u v : Bool × Fin 4} (eq : labelIndex u = labelIndex v) : u = v := by
  obtain ⟨bit, low⟩ := join_inj eq
  apply Prod.ext _ low
  cases hu : u.1 <;> cases hv : v.1 <;> simp_all

private def energyIndex {p : Nat} (hp : 0 < p) (D x : Nat) : Fin (1 + D*(p-1)^2) :=
  ⟨(energy p D x).toNat, by have := energy_bounds hp D x; omega⟩

/-- A bounded index for the original tuple, given a p-symbol numbering of the
    table's scalar outputs. All three factors are packed in mixed radix. -/
def encodedColor {k : Type} {p D R : Nat} (hp : 0 < p) (rank : k → Fin p)
    (aux : Nat → Fin R → k) (x : Nat) : Fin (budget p D R) :=
  let tags := (color p D aux x).1
  join (join (word D (fun i => labelIndex (tags i))) (energyIndex hp D x))
    (word R (fun i => rank (aux x i)))

/-- Encoding preserves and reflects equality of the full tuple on all inputs. -/
theorem encodedColor_eq_iff {k : Type} {p D R : Nat} (hp : 0 < p)
    {rank : k → Fin p} (faithful : Function.Injective rank) (aux : Nat → Fin R → k) (x y : Nat) :
    encodedColor (D := D) hp rank aux x = encodedColor (D := D) hp rank aux y ↔
      color p D aux x = color p D aux y := by
  constructor
  · intro eq
    obtain ⟨first, field⟩ := join_inj eq
    obtain ⟨tags, norm⟩ := join_inj first
    apply Prod.ext
    · funext i
      exact labelIndex_inj (congrFun (word_inj D tags) i)
    · apply Prod.ext
      · have valEq := congrArg Fin.val norm
        change (energy p D x).toNat = (energy p D y).toNat at valEq
        have := (energy_bounds hp D x).1
        have := (energy_bounds hp D y).1
        change energy p D x = energy p D y
        omega
      · funext i
        exact faithful (congrFun (word_inj R field) i)
  · intro eq
    have tags := congrArg Prod.fst eq
    have norm : energy p D x = energy p D y := congrArg (fun t => t.2.1) eq
    have ei : energyIndex hp D x = energyIndex hp D y := Fin.ext (congrArg Int.toNat norm)
    have field : aux x = aux y := congrArg (fun t => t.2.2) eq
    unfold encodedColor
    dsimp only
    rw [tags, ei, field]

/-- The repository's three-color predicate on every nonconstant AP in [0,N). -/
def ValidOn {C : Nat} (N : Nat) (paint : Nat → Fin C) : Prop :=
  ∀ a s, 0 < s → a+3*s < N →
    AtLeastThreeColors (paint a).val (paint (a+s)).val (paint (a+2*s)).val (paint (a+3*s)).val

private theorem three_of_reflects {α : Type} {raw : Nat → α} {code : Nat → Nat}
    (reflects : ∀ x y, code x = code y → raw x = raw y) {a b c d : Nat}
    (ok : ¬ AtMostTwo (raw a) (raw b) (raw c) (raw d)) :
    AtLeastThreeColors (code a) (code b) (code c) (code d) := by
  apply Classical.byContradiction
  intro fewer
  apply ok
  unfold AtLeastThreeColors at fewer
  have := reflects a b
  have := reflects a c
  have := reflects a d
  have := reflects b c
  have := reflects b d
  have := reflects c d
  by_cases ab : code a = code b
  · by_cases ac : code a = code c
    · exact ⟨raw a,raw d,by grind only⟩
    · exact ⟨raw a,raw c,by grind only⟩
  · exact ⟨raw a,raw b,by grind only⟩

private theorem valid_encoding {k : Type} {p D R N : Nat} (hp : 0 < p)
    {rank : k → Fin p} (faithful : Function.Injective rank) {aux : Nat → Fin R → k}
    (ok : ∀ a b c d : Nat, a < b → a+c = b+b → b+d = c+c → d < p^D →
      ¬ AtMostTwo (color p D aux a) (color p D aux b) (color p D aux c) (color p D aux d))
    (size : N ≤ p^D) : ValidOn N (encodedColor (D := D) hp rank aux) := by
  intro a s pos bound
  apply three_of_reflects (raw := color p D aux)
    (fun x y h => (encodedColor_eq_iff (D := D) hp faithful aux x y).mp (Fin.ext h))
  exact ok a (a+s) (a+2*s) (a+3*s) (by omega) (by omega) (by omega) (by omega)

/-- It suffices to separate mirrors whose digit vectors form an integer AP. -/
theorem of_affine_mirror_free {p D N r : Nat} (odd : p%2=1) (size : N≤p^D)
    (aux : Nat → Fin r)
    (free : ∀ a s, 0<s → a+3*s<N →
      (∀ j, j<D →
        MirrorDigitTransfer.digit p j a + MirrorDigitTransfer.digit p j (a+2*s) =
          2*MirrorDigitTransfer.digit p j (a+s) ∧
        MirrorDigitTransfer.digit p j (a+s) + MirrorDigitTransfer.digit p j (a+3*s) =
          2*MirrorDigitTransfer.digit p j (a+2*s)) →
      aux a = aux (a+3*s) → aux (a+s) ≠ aux (a+2*s)) :
    ∃ paint : Nat → Fin (8^D * (1+D*(p-1)^2) * r), ValidOn N paint := by
  have hp : 0<p := by omega
  let base := encodedColor (D := D) hp id (fun _ => fun i : Fin 0 => Fin.elim0 i)
  let paint x := join (base x) (aux x)
  have reflect (x y : Nat) (eq : (paint x).val = (paint y).val) :
      color p D aux x = color p D aux y := by
    obtain ⟨b,a⟩ := join_inj (h := base x) (h' := base y) (l := aux x) (l' := aux y) (Fin.ext eq)
    have raw := (encodedColor_eq_iff (D := D) hp (rank := id) (fun _ _ h => h)
      (fun _ => fun i : Fin 0 => Fin.elim0 i) x y).mp b
    have tags := congrArg Prod.fst raw
    have norm := congrArg (fun t => t.2.1) raw
    exact Prod.ext tags (Prod.ext norm a)
  suffices ∃ f : Nat → Fin (budget p D 0 * r), ValidOn N f by
    rw [show budget p D 0 = 8^D * (1+D*(p-1)^2) from Nat.mul_one _] at this
    exact this
  refine ⟨paint,?_⟩
  intro a s pos last
  apply three_of_reflects (raw := color p D aux) reflect
  intro two
  obtain ⟨outer,inner,_⟩ := two_colors_force_mirror aux odd (by omega : a<a+s)
    (by omega : a+(a+2*s)=a+s+(a+s)) (by omega : a+s+(a+3*s)=a+2*s+(a+2*s))
    (Nat.lt_of_lt_of_le last size) two
  apply free a s pos last _ (congrArg (fun t => t.2.2) outer) (congrArg (fun t => t.2.2) inner)
  intro j hj
  have h := MirrorDigitTransfer.mirror_digits_lift odd j (by omega : a≤a+s)
    (by omega : a+(a+2*s)=a+s+(a+s)) (by omega : a+s+(a+3*s)=a+2*s+(a+2*s))
    (fun i hi => congrFun (congrArg Prod.fst outer) ⟨i,by omega⟩)
    (fun i hi => congrFun (congrArg Prod.fst inner) ⟨i,by omega⟩)
  omega

/-- An arbitrary auxiliary palette can be paired with the digit guard and
    square energy. The palette size need not be a power of the radix. -/
theorem of_mirror_free {p D N r : Nat} (odd : p%2=1) (size : N≤p^D)
    (aux : Nat → Fin r)
    (free : ∀ a s, 0<s → a+3*s<N → aux a = aux (a+3*s) → aux (a+s) ≠ aux (a+2*s)) :
    ∃ paint : Nat → Fin (8^D * (1+D*(p-1)^2) * r), ValidOn N paint :=
  of_affine_mirror_free odd size aux (fun a s hs hN _ => free a s hs hN)

/-- A supplied separating table over a p-symbol field gives the specified
    coloring into Fin (budget p D R) for every N up to p^D. -/
theorem interval_palette {k : Type} [Field k] {p D R N : Nat} [IsCharP k p]
    (odd : p%2 = 1) (two : (2:k) ≠ 0) {rank : k → Fin p} (faithful : Function.Injective rank)
    {f : (Fin D → k) → Fin R → k} (sep : SeparatesVec D R k f) (size : N ≤ p^D) :
    ValidOn N (encodedColor (D := D) (by omega : 0 < p) rank (fun x => f (fieldDigits k p D x))) :=
  valid_encoding (by omega) faithful
    (fun _ _ _ _ inc mid₁ mid₂ bound => interval_three_colors odd two sep inc mid₁ mid₂ bound) size

/-- Use the p-element carrier for the comb specialization, so the field-symbol
    numbering is the identity. The field and cyclic extension data are inputs. -/
theorem comb_interval_palette {p : Nat} [Field (Fin p)] [IsCharP (Fin p) p]
    (odd : p%2 = 1) (hc : CharGt5 (Fin p)) (E3 : CyclicExt (Fin p) 3)
    (E5 : CyclicExt (Fin p) 5) (m N : Nat) (size : N ≤ p^(42*m+4)) :
    ∃ paint : Nat → Fin (8^(42*m+4) * (1 + (42*m+4)*(p-1)^2) * p^(10*m+1)),
      ValidOn N paint := by
  obtain ⟨f,ok⟩ := comb_interval_three_colors odd hc E3 E5 m
  let aux := fun x => f (fieldDigits (Fin p) p (42*m+4) x)
  exact ⟨encodedColor (D := 42*m+4) (by omega) id aux,
    valid_encoding (by omega) (fun _ _ h => h) ok size⟩

#print axioms encodedColor_eq_iff
#print axioms interval_palette
#print axioms comb_interval_palette

end PathWeaverFormal.DigitPalette
