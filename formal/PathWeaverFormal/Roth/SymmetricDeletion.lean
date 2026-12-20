import PathWeaverFormal.Roth.Sums

/-! The two-sided deletion step in FIXED-WINDOW. Positions, not values,
are deleted. The two signs left on the undeleted list are units even for
a composite modulus. -/
namespace PathWeaverFormal.Roth.SymmetricDeletion
open Classical Sift
noncomputable section
variable {n : Nat} [NeZero n] {ι : Type}

def selection (xs : List ι) (k : ι → G n) (A : ι → Bool) :=
  sm xs (fun i => if A i then k i else 0)

def keep (xs : List ι) (A B : ι → Bool) :=
  xs.filter (fun i => A i == B i)

def signed (k : ι → G n) (A : ι → Bool) (i : ι) :=
  if A i then k i else -k i

theorem eliminate (xs : List ι) (k : ι → G n) (A B : ι → Bool) :
    sm (keep xs A B) (signed k A) =
      selection xs k A - selection xs k (fun i => !(B i)) := by
  induction xs with
  | nil => simp [keep,selection]
  | cons i xs ih =>
    unfold keep selection at *
    cases ha : A i <;> cases hb : B i <;>
      simp [ha,hb,sm.cons,signed] at * <;> grind only

def gap (S : G n → Prop) (z : G n) :=
  ∃ u v, S u ∧ S v ∧ z=u-v

/-- Independence relative to S-S, stated using pairs of subset sums. -/
def separated (xs : List ι) (k : ι → G n) (S : G n → Prop) (I : ι → Prop) :=
  ∀ A B : ι → Bool, (∀ i ∈ xs, ¬I i → A i=B i) →
    gap S (selection xs k A - selection xs k B) → ∀ i ∈ xs, A i=B i

theorem outside_injective {xs : List ι} {k : ι → G n} {S : G n → Prop}
    {I : ι → Prop} {A B : ι → Bool} (ind : separated xs k S I)
    (ha : S (selection xs k A)) (hb : S (selection xs k B))
    (off : ∀ i ∈ xs, ¬I i → A i=B i) :
    ∀ i ∈ xs, A i=B i :=
  ind A B off ⟨_,_,ha,hb,rfl⟩

theorem retained {xs : List ι} {k : ι → G n} {S : G n → Prop}
    {I : ι → Prop} {A B : ι → Bool}
    (ha : S (selection xs k A)) (hb : S (selection xs k (fun i => !(B i))))
    (onI : ∀ i ∈ xs, I i → A i=B i) :
    gap S (sm (keep xs A B) (signed k A)) ∧
    (∀ i ∈ xs, I i → i ∈ keep xs A B) ∧
    (∀ w : G n → Nat, (∀ z, w (-z)=w z) →
      ((keep xs A B).map (fun i => w (signed k A i))).prod =
      ((keep xs A B).map (fun i => w (k i))).prod) := by
  refine ⟨⟨_,_,ha,hb,eliminate xs k A B⟩,?_,?_⟩
  · intro i hi h
    exact List.mem_filter.mpr ⟨hi,by simp [onI i hi h]⟩
  · intro w symm
    have e : (fun i => w (signed k A i))=(fun i => w (k i)) := by
      funext i
      unfold signed
      split <;> simp [symm]
    rw [e]

#print axioms retained
end
end PathWeaverFormal.Roth.SymmetricDeletion
