import PathWeaverFormal.FiniteTables

/-!
Tight ranks g and 2g on a 3g-element universe. A single response at each
end does not suffice, even if the response functions are unrelated.
-/
namespace PathWeaverFormal.NestedSingleton
open Classical FiniteTables
variable {n g : Nat}

private abbrev Family (n : Nat) := Fin n → Prop
noncomputable def size (S : Family n) : Nat := cnt (List.finRange n) S

private theorem single (i : Fin n) : size (fun z => z=i)=1 := by
  have aux (xs : List (Fin n)) (nd : xs.Nodup) :
      cnt xs (fun z => z=i) = if i ∈ xs then 1 else 0 := by
    induction xs with
    | nil => simp [cnt]
    | cons x xs ih =>
      obtain ⟨miss,ok⟩ := List.nodup_cons.mp nd
      rw [cnt_cons,ih ok]
      by_cases e : x=i
      · subst x; simp [miss]
      · simp [e,Ne.symm e]
  simp [size,aux _ (List.nodup_finRange _)]

private theorem insert_one {S : Family n} {i : Fin n} (h : ¬S i) :
    size (fun z => S z ∨ z=i) = size S+1 := by
  rw [← single i]
  apply cnt_pieces <;> grind

private theorem inside {A B : Family n} (sub : ∀ i, A i → B i) : size A≤size B :=
  cnt_mono (fun i _ => sub i)

private theorem joint {A B : Family n} (dis : ∀ i, A i → ¬B i) :
    size (fun z => A z ∨ B z) = size A+size B :=
  cnt_pieces (fun _ => Iff.rfl) dis

private theorem comp (S : Family n) : size (fun i => ¬S i)+size S=n := by
  unfold size
  rw [cnt_neg,List.length_finRange]

private theorem extend {P X : Family n} (sub : ∀ i, P i → X i)
    (lo : size P ≤ g) (hi : g ≤ size X) :
    ∃ S : Family n, size S=g ∧ (∀ i, P i → S i) ∧ (∀ i, S i → X i) := by
  suffices ∀ d : Nat, g ≤ size P + d →
      ∃ S : Family n, size S=g ∧ (∀ i, P i → S i) ∧ (∀ i, S i → X i) from
    this g (by omega)
  intro d
  induction d generalizing P with
  | zero => intro h;exact ⟨P,by omega,fun _ => id,sub⟩
  | succ d ih =>
    intro h
    by_cases done : size P=g
    · exact ⟨P,done,fun _ => id,sub⟩
    have some : ∃ i, X i ∧ ¬P i := by
      apply byContradiction
      intro missing
      have bad := inside (A := X) (B := P) (by grind)
      omega
    obtain ⟨i,hx,hp⟩ := some
    have step := insert_one hp
    obtain ⟨S,s,a,b⟩ := ih (P := fun z => P z ∨ z=i) (by grind) (by omega) (by omega)
    exact ⟨S,s,fun j hj => a j (Or.inl hj),b⟩

private theorem subset (X : Family n) (hi : g≤size X) :
    ∃ S : Family n, size S=g ∧ (∀ i, S i → X i) := by
  obtain ⟨S,s,_,sub⟩ := extend (P := fun _ => False) (by simp)
    (by simp [size,cnt_const]) hi
  exact ⟨S,s,sub⟩

/-- For disjoint g-sets A and B, the lower response is outside A, and
    the upper response (on the complement of B) is outside B. A miss
    means the lower response lies in B and the upper response lies in A. -/
def Wins (g : Nat) (f h : Family n → Fin n) :=
  (∀ A, size A=g → ¬A (f A)) ∧ (∀ A, size A=g → ¬A (h A)) ∧
  ∀ A B, size A=g → size B=g → (∀ i, A i → ¬B i) → B (f A) → ¬A (h B)

private theorem cycle (dim : n=3*g) {f h : Family n → Fin n} (ok : Wins g f h)
    {A B : Family n} (a : size A=g) (b : size B=g) (dis : ∀ i, A i → ¬B i) :
    B (f A) ↔ ¬A (f B) := by
  let C : Family n := fun i => ¬(A i ∨ B i)
  have c : size C=g := by
    have eq := comp (fun i => A i ∨ B i)
    rw [joint dis,a,b] at eq
    unfold C
    omega
  have bad₁ := ok.2.2 A C a c (by unfold C;grind)
  have bad₂ := ok.2.2 B C b c (by unfold C;grind)
  have bad₃ := ok.2.2 A B a b dis
  have bad₄ := ok.2.2 B A b a (by grind)
  have bad₅ := ok.2.2 C A c a (by unfold C;grind)
  have bad₆ := ok.2.2 C B c b (by unfold C;grind)
  have fa := ok.1 A a
  have fb := ok.1 B b
  have fc := ok.1 C c
  have ha := ok.2.1 A a
  have hb := ok.2.1 B b
  have hc := ok.2.1 C c
  unfold C at *
  grind

private theorem exchange {A : Family n} {a i : Fin n} (ha : A a) (hi : ¬A i) :
    size (fun j => (A j ∧ j≠a) ∨ j=i) = size A := by
  rw [insert_one (by simp [hi] : ¬(A i ∧ i≠a)),← single a]
  unfold size
  symm
  apply cnt_pieces <;> grind

/-- Exact obstruction for every g ≥ 2. -/
theorem impossible (large : 2≤g) (dim : n=3*g) (f h : (Fin n → Prop) → Fin n) :
    ¬Wins g f h := by
  intro ok
  obtain ⟨A,a,_⟩ := subset (fun _ : Fin n => True)
    (show g ≤ _ by simp [size,cnt_const];omega)
  let i := f A
  have hi : ¬A i := ok.1 A a
  let X : Family n := fun j => ¬(A j ∨ j=i)
  have len : size X+1=2*g := by
    have e := comp (fun j => A j ∨ j=i)
    rw [insert_one hi,a] at e
    unfold X
    omega
  let replace (v : Fin n) : Family n := fun j => (A j ∧ j≠v) ∨ j=i
  let index (v : Fin n) := f (replace v)
  have rule (S : Family n) (s : size S=g) (sub : ∀ j, S j → X j) :
      A (f S) ∧ ∀ v, A v → (S (index v) ↔ f S=v) := by
    have e := cycle dim ok a s (by unfold X at sub;grind)
    have out : ¬S i := by unfold X at sub;grind
    have hit : A (f S) := by change ¬S (f A) at out;grind
    refine ⟨hit,?_⟩
    intro v hv
    have eq : size (replace v)=g := (exchange hv hi).trans a
    have c := cycle dim ok eq s (by unfold X at sub;unfold replace;grind)
    unfold index
    rw [c]
    unfold replace
    grind
  obtain ⟨B,b,sub⟩ := subset X (show g ≤ _ by omega)
  obtain ⟨hit,unique⟩ := rule B b sub
  have used := sub _ ((unique (f B) hit).mpr rfl)
  let X' : Family n := fun z => X z ∧ z≠index (f B)
  have cut : size X = size X' + 1 := by
    rw [← single (index (f B))]
    unfold size X'
    apply cnt_pieces <;> grind
  obtain ⟨C,c,sub'⟩ := subset X' (show g ≤ _ by omega)
  obtain ⟨hit',unique'⟩ := rule C c (fun z hz => (sub' z hz).1)
  have diff : f C≠f B := fun e =>
    (sub' _ ((unique' _ hit).mpr e)).2 rfl
  have used' := (sub' _ ((unique' _ hit').mpr rfl)).1
  let P : Family n := fun z => z=index (f B) ∨ z=index (f C)
  have small : size P≤g := by
    have e : size P ≤ size (fun z => z=index (f B)) + size (fun z => z=index (f C)) :=
      cnt_or _ _ _
    rw [single,single] at e
    omega
  obtain ⟨D,d,both,subD⟩ := extend (X := X) (P := P) (by unfold P;grind) small (by omega)
  have force := (rule D d subD).2
  have first := (force _ hit).mp (both _ (Or.inl rfl))
  have second := (force _ hit').mp (both _ (Or.inr rfl))
  exact diff (second.symm.trans first)


private theorem normalize (large : 2≤g) (dim : n=3*g) (f : Family n → Fin n) :
    ∃ F : Family n → Fin n, ∀ A, size A=g →
      ¬A (F A) ∧ (¬A (f A) → F A=f A) := by
  have point (A : Family n) : ∃ i, size A=g → ¬A i ∧ (¬A (f A) → i=f A) := by
    by_cases good : size A=g ∧ A (f A)
    · have other : ∃ i, ¬A i := by
        apply byContradiction
        intro full
        have le := inside (A := fun _ => True) (B := A) (by grind)
        rw [show size (fun _ : Fin n => True)=n by simp [size,cnt_const]] at le
        omega
      obtain ⟨i,miss⟩ := other
      exact ⟨i,by grind⟩
    · exact ⟨f A,by grind⟩
  exact ⟨fun A => choose (point A),fun A => choose_spec (point A)⟩

/-- The witnesses stay inside A or outside Y even for unrestricted probes. -/
theorem missed (large : 2≤g) (dim : n=3*g) (l u : (Fin n → Prop) → Fin n) :
    ∃ A Y : Fin n → Prop, size A=g ∧ size Y=2*g ∧ (∀ j, A j → Y j) ∧
      (Y (l A) → A (l A)) ∧ (Y (u Y) → A (u Y)) := by
  obtain ⟨f,hf⟩ := normalize large dim l
  obtain ⟨h,hh⟩ := normalize large dim (fun B => u (fun i => ¬B i))
  apply byContradiction
  intro bad
  apply impossible large dim f h
  refine ⟨fun A a => (hf A a).1,fun B b => (hh B b).1,?_⟩
  intro A B a b dis left right
  have cut := comp B
  refine bad ⟨A,(fun i => ¬B i),a,by omega,dis,?_,?_⟩
  · have := (hf A a).2
    grind
  · by_cases p : B (u (fun i => ¬B i))
    · exact fun np => False.elim (np p)
    · have eq := (hh B b).2 p
      exact fun _ => eq ▸ right

#print axioms impossible
#print axioms missed
end PathWeaverFormal.NestedSingleton
