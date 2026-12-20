import PathWeaverFormal.DigitAsymptotic

/-!
The two formulations of Erdős and Freud's question, and the conflict
graph whose vertices are unordered pairs of distinct positions. We use
positions 0,...,N-1 throughout and represent each pair in increasing order.
-/
namespace PathWeaverFormal.PairConflict
open Jsp158
variable {N r : Nat} {c : Nat → Nat}

def Bounded (N r : Nat) (c : Nat → Nat) := ∀ i, i<N → c i<r

def Legal (N : Nat) (c : Nat → Nat) :=
  ∀ a d, 0<d → a+3*d<N →
    AtLeastThreeColors (c a) (c (a+d)) (c (a+2*d)) (c (a+3*d))

theorem color_iff : h N ≤ r ↔ ∃ c, Bounded N r c ∧ Legal N c := by
  constructor
  · intro le
    obtain ⟨arr,sz,valid,bounded⟩ := (h_spec N).1
    exact ⟨getColor arr,fun i hi => Nat.lt_of_lt_of_le (bounded i (by omega)) le,
      fun a d hd last => valid a d hd (by omega)⟩
  · rintro ⟨f,b,ok⟩
    apply (h_spec N).2
    let arr := Array.ofFn (fun i : Fin N => f i.val)
    have sz : arr.size=N := by simp [arr]
    have atIdx (i : Nat) (hi : i<N) : getColor arr i=f i := by simp [getColor,arr,hi]
    refine ⟨arr,sz,?_,?_⟩
    · intro a d hd last
      rw [atIdx a (by omega),atIdx (a+d) (by omega),atIdx (a+2*d) (by omega),
        atIdx (a+3*d) (by omega)]
      exact ok a d hd (by omega)
    · intro i hi
      rw [atIdx i (by omega)]
      exact b i (by omega)

def Partition (N r : Nat) (c : Nat → Nat) :=
  Bounded N r c ∧ ∀ j, j<r → ∃ i, i<N ∧ c i=j

def TwoClasses (N r : Nat) (c : Nat → Nat) :=
  ∃ i j, i<r ∧ j<r ∧ i≠j ∧ ∃ a d, 0<d ∧ a+3*d<N ∧
    (c a=i ∨ c a=j) ∧ (c (a+d)=i ∨ c (a+d)=j) ∧
    (c (a+2*d)=i ∨ c (a+2*d)=j) ∧ (c (a+3*d)=i ∨ c (a+3*d)=j)

/-- Only decompositions into r nonempty parts are quantified over. -/
def Forces (N r : Nat) := 2≤r ∧ r≤N ∧ ∀ c, Partition N r c → TwoClasses N r c

private theorem two_iff (hr : 2≤r) (b : Bounded N r c) :
    TwoClasses N r c ↔ ¬Legal N c := by
  constructor
  · rintro ⟨i,j,_,_,_,a,d,hd,last,u,v,w,z⟩ ok
    have h := ok a d hd last
    unfold AtLeastThreeColors at h
    grind only
  · intro fail
    apply Classical.byContradiction
    intro no
    apply fail
    intro a d hd last
    apply Classical.byContradiction
    intro few
    have x := b a (by omega)
    have y := b (a+d) (by omega)
    have z := b (a+2*d) (by omega)
    have w := b (a+3*d) last
    unfold AtLeastThreeColors at few
    apply no
    by_cases h₁ : c a=c (a+d)
    · by_cases h₂ : c a=c (a+2*d)
      · by_cases h₃ : c a=c (a+3*d)
        · let other := if c a=0 then 1 else 0
          exact ⟨c a,other,x,by unfold other; split <;> omega,by unfold other; split <;> omega,
            a,d,hd,last,by grind only⟩
        · exact ⟨_,_,x,w,h₃,a,d,hd,last,by grind only⟩
      · exact ⟨_,_,x,z,h₂,a,d,hd,last,by grind only⟩
    · exact ⟨_,_,x,y,h₁,a,d,hd,last,by grind only⟩

private theorem refineColor {f g : Nat → Nat} (ok : Legal N f)
    (reflect : ∀ i j, i<N → j<N → g i=g j → f i=f j) : Legal N g := by
  intro a d hd last
  have h := ok a d hd last
  have xy := reflect a (a+d) (by omega) (by omega)
  have xz := reflect a (a+2*d) (by omega) (by omega)
  have xw := reflect a (a+3*d) (by omega) last
  have yz := reflect (a+d) (a+2*d) (by omega) (by omega)
  have yw := reflect (a+d) (a+3*d) (by omega) last
  have zw := reflect (a+2*d) (a+3*d) (by omega) last
  unfold AtLeastThreeColors at *
  grind only

private theorem exact_min (N : Nat) : ∃ c, Partition N (h N) c ∧ Legal N c := by
  obtain ⟨f,b,ok⟩ := color_iff.mp (Nat.le_refl (h N))
  refine ⟨f,⟨b,?_⟩,ok⟩
  intro j hj
  apply Classical.byContradiction
  intro no
  have ne (i) (hi : i<N) : f i≠j := fun e => no ⟨i,hi,e⟩
  let g i := if f i<j then f i else f i-1
  have bound : Bounded N (h N-1) g := by
    intro i hi
    have := b i hi
    have := ne i hi
    unfold g
    split <;> omega
  have safe : Legal N g := refineColor ok (by
    intro i k hi hk e
    have := ne i hi
    have := ne k hk
    unfold g at e
    split at e <;> split at e <;> omega)
  have := color_iff.mpr ⟨g,bound,safe⟩
  omega

private theorem repeatColor (b : Bounded N r c) (lt : r<N) :
    ∃ i j, i<N ∧ j<N ∧ i≠j ∧ c i=c j := by
  apply Classical.byContradiction
  intro no
  let xs := (List.range N).map c
  have nd : xs.Nodup := by
    suffices ∀ l : List Nat, l.Nodup → (∀ i ∈ l, i<N) → (l.map c).Nodup from
      this _ List.nodup_range (fun _ h => List.mem_range.mp h)
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro distinct loc
      obtain ⟨out,tail⟩ := List.nodup_cons.mp distinct
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail (fun j hj => loc j (by simp [hj]))⟩
      intro hit
      obtain ⟨j,hj,h⟩ := List.mem_map.mp hit
      exact no ⟨i,j,loc _ (by simp),loc j (by simp [hj]),fun e => out (e ▸ hj),h.symm⟩
  have sub : xs ⊆ List.range r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (b _ (List.mem_range.mp hi))
  have := List.Nodup.length_le_of_subset nd sub
  simp [xs] at this
  omega

theorem exact_partition (le : h N≤r) (cap : r≤N) : ∃ c, Partition N r c ∧ Legal N c := by
  induction r with
  | zero =>
    rw [← show h N=0 by omega]
    exact exact_min _
  | succ r ih =>
    by_cases e : h N=r+1
    · rw [← e]; exact exact_min _
    obtain ⟨f,⟨b,all⟩,ok⟩ := ih (by omega) (by omega)
    obtain ⟨i,j,hi,hj,ne,same⟩ := repeatColor b cap
    let g x := if x=i then r else f x
    refine ⟨g,⟨?_,?_⟩,refineColor ok ?_⟩
    · intro x hx
      have := b x hx
      unfold g; split <;> omega
    · intro u hu
      by_cases ur : u=r
      · exact ⟨i,hi,by simp [g,ur]⟩
      obtain ⟨x,hx,h⟩ := all u (by omega)
      by_cases xi : x=i
      · subst x; exact ⟨j,hj,by simp [g,Ne.symm ne,← same,h]⟩
      · exact ⟨x,hx,by simp [g,xi,h]⟩
    · intro x y hx hy eq
      have := b x hx
      have := b y hy
      unfold g at eq
      split at eq <;> split at eq <;> grind

theorem forces_iff (hr : 2≤r) (cap : r≤N) : Forces N r ↔ r<h N := by
  constructor
  · intro forced
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨f,part,ok⟩ := exact_partition le cap
    exact (two_iff hr part.1).mp (forced.2.2 f part) ok
  · intro lt
    refine ⟨hr,cap,fun f part => (two_iff hr part.1).mpr ?_⟩
    exact fun ok => Nat.not_le_of_lt lt (color_iff.mpr ⟨f,part.1,ok⟩)

/-- For N≥4 the last forced number of nonempty parts is h(N)-1. -/
theorem original_threshold (large : 4≤N) :
    Forces N (h N-1) ∧ ∀ r, Forces N r → r≤h N-1 := by
  have upper : h N≤N := color_iff.mpr ⟨id,fun _ hi => hi,by
    intro a d hd _
    exact Or.inl ⟨by simp;omega,by simp;omega,by simp;omega⟩⟩
  obtain ⟨f,⟨b,_⟩,ok⟩ := exact_min N
  have lower : 3≤h N := by
    have colors := ok 0 1 (by decide) (by omega)
    have x := b 0 (by omega)
    have y := b 1 (by omega)
    have z := b 2 (by omega)
    have w := b 3 (by omega)
    change AtLeastThreeColors (f 0) (f 1) (f 2) (f 3) at colors
    unfold AtLeastThreeColors at colors
    omega
  refine ⟨(forces_iff (by omega) (by omega)).mpr (by omega),?_⟩
  intro r fr
  have := (forces_iff fr.1 fr.2.1).mp fr
  omega

/-- One vertex for each unordered pair, represented in increasing order. -/
def Six (a d : Nat) (p : Nat × Nat) : Prop :=
  p=(a,a+d) ∨ p=(a,a+2*d) ∨ p=(a,a+3*d) ∨
  p=(a+d,a+2*d) ∨ p=(a+d,a+3*d) ∨ p=(a+2*d,a+3*d)

def Independent (N : Nat) (S : Nat × Nat → Prop) :=
  ∀ a d, 0<d → a+3*d<N → ∀ p q, Six a d p → Six a d q → S p → S q → p=q

def Same (c : Nat → Nat) (p : Nat × Nat) := c p.1 = c p.2

def Permitted (N : Nat) (S : Nat × Nat → Prop) (c : Nat → Nat) :=
  ∀ i j, i<j → j<N → c i=c j → S (i,j)

private theorem one_pair {a d : Nat} (pos : 0<d) :
    AtLeastThreeColors (c a) (c (a+d)) (c (a+2*d)) (c (a+3*d)) ↔
    ∀ p q, Six a d p → Six a d q → Same c p → Same c q → p=q := by
  unfold AtLeastThreeColors
  constructor
  · intro h p q hp hq u v
    unfold Same at u v
    unfold Six at hp hq
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp at u v <;> grind only
  · intro h
    have no (p q : Nat × Nat) (hp : Six a d p) (hq : Six a d q) (ne : p≠q) :
        ¬(Same c p ∧ Same c q) := fun z => ne (h _ _ hp hq z.1 z.2)
    by_cases ab : c a=c (a+d)
    · have u (p) (hp : Six a d p) (ne : (a,a+d)≠p) : ¬Same c p :=
        fun same => no _ _ (Or.inl rfl) hp ne ⟨ab,same⟩
      exact Or.inr (Or.inr (Or.inl ⟨u (a,a+2*d) (by simp [Six]) (by simp;omega),
        u (a,a+3*d) (by simp [Six]) (by simp;omega),
        u (a+2*d,a+3*d) (by simp [Six]) (by simp;omega)⟩))
    by_cases ac : c a=c (a+2*d)
    · have u (p) (hp : Six a d p) (ne : (a,a+2*d)≠p) : ¬Same c p :=
        fun same => no _ _ (Or.inr (Or.inl rfl)) hp ne ⟨ac,same⟩
      exact Or.inr (Or.inl ⟨ab,u (a,a+3*d) (by simp [Six]) (by simp;omega),
        u (a+d,a+3*d) (by simp [Six]) (by simp;omega)⟩)
    by_cases bc : c (a+d)=c (a+2*d)
    · have u (p) (hp : Six a d p) (ne : (a+d,a+2*d)≠p) : ¬Same c p :=
        fun same => no _ _ (by simp [Six]) hp ne ⟨bc,same⟩
      exact Or.inr (Or.inl ⟨ab,u (a,a+3*d) (by simp [Six]) (by simp;omega),
        u (a+d,a+3*d) (by simp [Six]) (by simp;omega)⟩)
    · exact Or.inl ⟨ab,ac,bc⟩

theorem legal_iff_independent : Legal N c ↔ Independent N (Same c) :=
  ⟨fun ok a d pos last => (one_pair pos).mp (ok a d pos last),
   fun ind a d pos last => (one_pair pos).mpr (ind a d pos last)⟩

/-- Equivalence to minimizing the chromatic number of the complement of
    a conflict-free pair family. No transitivity is imposed on S. -/
theorem conflict_iff :
    h N≤r ↔ ∃ S, Independent N S ∧ ∃ c, Bounded N r c ∧ Permitted N S c := by
  rw [color_iff]
  constructor
  · rintro ⟨f,b,ok⟩
    exact ⟨Same f,legal_iff_independent.mp ok,f,b,fun _ _ _ _ e => e⟩
  · rintro ⟨S,ind,f,b,perm⟩
    refine ⟨f,b,legal_iff_independent.mpr ?_⟩
    intro a d pos last p q hp hq ep eq
    have admit (z) (hz : Six a d z) (ez : Same f z) : S z := by
      unfold Six at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> exact perm _ _ (by omega) (by omega) ez
    exact ind a d pos last p q hp hq (admit p hp ep) (admit q hq eq)

#print axioms original_threshold
#print axioms conflict_iff
end PathWeaverFormal.PairConflict
