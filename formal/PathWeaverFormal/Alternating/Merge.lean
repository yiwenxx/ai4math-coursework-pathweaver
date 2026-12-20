import PathWeaverFormal.Alternating.Reverse

/-! A two-palette recursion. Only one side pays for all subblocks. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette ShellTables

abbrev Rel (β : Type) := β → β → β → β → Prop

variable {β : Type} {m n d s g u U V P : Nat} {xs : List β}

def aligned (X : β → Point n) : Rel β := fun a b c z =>
  Line (X a) (X b) (X c) (X z) ∧ X b≠X c

def swap (R : Rel β) : Rel β := fun b a z c => R a b c z

def Pairing (xs : List β) (R : Rel β) (U V : Nat) : Prop :=
  ∃ (F : β → Fin U) (G : β → Fin V),
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs, R a b c z → F a=F z → G b≠G c

theorem Pairing.swap_iff (R : Rel β) : Pairing xs (swap R) V U ↔ Pairing xs R U V := by
  constructor
  · rintro ⟨F,G,h⟩
    exact ⟨G,F,fun a ha b hb c hc z hz r s t => h b hb a ha z hz c hc r t s⟩
  · rintro ⟨F,G,h⟩
    exact ⟨G,F,fun b hb a ha z hz c hc r s t => h a ha b hb c hc z hz r t s⟩

theorem Pairing.enlarge {U' V' : Nat} {R : Rel β}
    (h : Pairing xs R U V) (hu : U≤U') (hv : V≤V') : Pairing xs R U' V' := by
  obtain ⟨F,G,ok⟩ := h
  exact ⟨fun x => (F x).castLE hu,fun x => (G x).castLE hv,
    fun a ha b hb c hc z hz r s t =>
      ok _ ha _ hb _ hc _ hz r (Fin.ext (congrArg (@Fin.val U') s)) (Fin.ext (congrArg (@Fin.val V') t))⟩

theorem trivial_right {B : Nat} (xs : List β) (X : β → Point n)
    (h : ∀ x ∈ xs, Inside B (X x)) : Pairing xs (aligned X) 1 ((2*B+1)^n) := by
  exact ⟨fun _ => ⟨0,by decide⟩,fun x => encode B (X x),fun _ _ b hb c hc _ _ r _ eq =>
    r.2 (decode (h b hb) (h c hc) eq)⟩

theorem merge (xs : List β) (R : Rel β) (A : Fin s → Rel β) (L : Fin m → Rel β)
    (hm : 0<m) (hg : 0<g) (few : 2*(s*d)≤2^u)
    (sub : ∀ i, Pairing xs (L i) U V)
    (cover : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs, R a b c z → ∃ j, A j a b c z)
    (step : ∀ j, ∃ (f : β → Fin P) (tests : β → List (Fin m → Prop)),
      (∀ x ∈ xs, (tests x).length ≤ d) ∧
      ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs, A j a b c z → f a=f z →
        ∃ T ∈ tests b, Dense g T ∧ ∀ i, T i → L i a b c z) :
    Pairing xs R (P^s*U^m) ((m*V)^(g*u)) := by
  let F (i) := Classical.choose (sub i)
  let G (i) := Classical.choose (Classical.choose_spec (sub i))
  let tests (z) := Classical.choose (Classical.choose_spec (step z))
  have hit (x : β) : ∃ ids : Fin (g*u) → Fin m, x ∈ xs →
      ∀ z, ∀ T ∈ tests z x, Dense g T → ∃ i, T (ids i) := by
    by_cases hx : x ∈ xs
    · obtain ⟨targets,len,part⟩ := combine_lists (d := d) (fun z => tests z x)
        (fun z => (Classical.choose_spec (Classical.choose_spec (step z))).1 x hx)
      obtain ⟨ids,good⟩ := hitting hm hg targets (Nat.le_trans (Nat.mul_le_mul_left _ len) few)
      exact ⟨ids,fun _ z T hp => good T (part z hp)⟩
    · exact ⟨fun _ => ⟨0,hm⟩,fun h => False.elim (hx h)⟩
  let ids x := Classical.choose (hit x)
  let remember (x : β) (j : Fin (g*u)) := join (ids x j) (G (ids x j) x)
  let f (x : β) := join (word s (fun z => Classical.choose (step z) x)) (word m (fun i => F i x))
  refine ⟨f,fun x => word (g*u) (remember x),?_⟩
  intro a ha b hb c hc z hz line out inn
  obtain ⟨j,hj⟩ := cover _ ha _ hb _ hc _ hz line
  have same := congrFun (word_inj s (join_inj out).1) j
  obtain ⟨T,mem,large,ok⟩ := (Classical.choose_spec (Classical.choose_spec (step j))).2
    a ha b hb c hc z hz hj same
  obtain ⟨i,hi⟩ := Classical.choose_spec (hit b) hb j T mem large
  obtain ⟨eq,val⟩ := join_inj (congrFun (word_inj (g*u) inn) i)
  rw [← eq] at val
  exact (Classical.choose_spec (Classical.choose_spec (sub (ids b i))))
    _ ha _ hb _ hc _ hz (ok _ hi) (congrFun (word_inj m (join_inj out).2) _) val

end PathWeaverFormal.Alternating
