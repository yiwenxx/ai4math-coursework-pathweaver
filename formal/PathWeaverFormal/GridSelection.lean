import PathWeaverFormal.BlockSelector
import PathWeaverFormal.FiniteTables

/-!
Two-sided selection with deterministic bucket labels. This is a variant
of the selection argument in Cinna Davis's solved-conjectures project.
The counting is over the actual input family rather than the entire
power set of the unary expansion.
-/
namespace PathWeaverFormal.GridSelection
open Classical FiniteTables BlockSelector DigitPalette
variable {α β : Type} {m n t L r J : Nat}

theorem covered_of_count {S : Fin m → Prop} (hm : 0<m)
    (small : cnt (List.finRange m) S ≤ r) : Covered S r := by
  let xs := (List.finRange m).filter (fun x => @decide (S x) (propDecidable _))
  change xs.length ≤ r at small
  let ids (i : Fin r) := if h : i.val < xs.length then xs[i.val] else (⟨0,hm⟩ : Fin m)
  refine ⟨ids,?_⟩
  intro x hx
  have mem : x ∈ xs := List.mem_filter.mpr ⟨by simp,decide_eq_true hx⟩
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem mem
  exact ⟨⟨i,by omega⟩,by simpa [ids,hi] using e⟩

private abbrev Symbol (t : Nat) := Fin (t*t+1)
private abbrev Key (t : Nat) := Symbol t × (Fin t → Symbol t)
def buckets (t : Nat) := (t*t+1)^(t+1)
private def encode (z : Key t) : Fin (buckets t) :=
  word (t+1) (Fin.cases z.1 z.2)

private theorem encode_inj {x y : Key t} (h : encode x=encode y) : x=y := by
  have eq := word_inj (t+1) h
  exact Prod.ext (congrFun eq 0) (funext fun j => congrFun eq j.succ)

private def pointsTo (x y : Key t) : Prop :=
  (∃ i, x.2 i = y.1) ∧ (∀ j, y.2 j ≠ x.1)

private theorem fresh (a : Fin t → Fin t → Symbol t) :
    ∃ x : Symbol t, ∀ i j, a i j ≠ x := by
  let ys := (List.finRange t).flatMap (fun i => (List.finRange t).map (a i))
  have len (xs : List (Fin t)) :
      (xs.flatMap (fun i => (List.finRange t).map (a i))).length = xs.length*t := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  apply Classical.byContradiction
  intro no
  have sub : List.finRange (t*t+1) ⊆ ys := by
    intro x _
    apply Classical.byContradiction
    intro bad
    exact no ⟨x,fun i j e => bad (List.mem_flatMap.mpr ⟨i,by simp,
      List.mem_map.mpr ⟨j,by simp,e⟩⟩)⟩
  have h := List.Nodup.length_le_of_subset (List.nodup_finRange _) sub
  simp [ys,len] at h
  omega

private theorem beats {P : Fin (buckets t) → Prop}
    (h : cnt (List.finRange (buckets t)) P < t) :
    ∃ x : Key t, ∀ y, P (encode y) → pointsTo x y := by
  have pos : 0<buckets t := Nat.pow_pos (Nat.succ_pos _)
  obtain ⟨idx,cover⟩ := covered_of_count pos (Nat.le_of_lt h)
  let get (i : Fin t) := if e : ∃ z : Key t, encode z = idx i then Classical.choose e
    else (⟨0,Nat.succ_pos _⟩,fun _ => ⟨0,Nat.succ_pos _⟩)
  obtain ⟨sym,miss⟩ := fresh (fun i => (get i).2)
  refine ⟨(sym,fun i => (get i).1),?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := cover _ hy
  have e : ∃ z : Key t, encode z = idx i := ⟨y,hi.symm⟩
  have eq : get i=y := by
    unfold get
    rw [dite_eq_left e]
    exact encode_inj ((Classical.choose_spec e).trans hi)
  subst y
  exact ⟨⟨i,rfl⟩,miss i⟩

/-- Counting hypotheses for one size cut. The same bounds apply to the
    complementary family, so no second probabilistic argument is needed. -/
structure Scales (U D l t d G M : Nat) : Prop where
  positive : 0<D
  attempts : 0<d
  few : 2*M≤2^d
  room : M<G^t
  margin : ∀ b, b+D≤U → G*buckets t*4*d*b^l ≤ (b+D)^l

private noncomputable def mass (xs : List α) (E : β → α → Prop) (w : β) := cnt xs (E w)

private theorem oneWay {D l d G b : Nat}
    (xs : List α) (inputs : List β) (E : β → α → Prop)
    (scale : Scales xs.length D l t d G inputs.length) (bound : b+D ≤ xs.length) :
    ∃ (key : β → Key t) (get : β → Key t → Fin l → α),
      (∀ w z i, get w z i ∈ xs) ∧
      (∀ w ∈ inputs, b+D ≤ mass xs E w → ∀ z i, E w (get w z i)) ∧
      ∀ w ∈ inputs, mass xs E w ≤ b → ∀ v z, (∀ i, E w (get v z i)) → pointsTo (key w) z := by
  have hd := scale.positive
  let P (w : β) (v : Fin l → α) := ∀ i, E w (v i)
  have count (w : β) : cnt (samples xs l) (P w) = (mass xs E w)^l := cnt_all _ _ _
  have pos : 0<(samples xs l).length := by rw [length_samples]; exact Nat.pow_pos (by omega)
  have high : (b+D)^l ≤ (samples xs l).length := by rw [length_samples]; exact Nat.pow_le_pow_left bound l
  obtain ⟨s,hs,F,hF,hits,rare⟩ := tables (samples xs l) inputs P pos
    (Nat.pow_pos (by omega : 0<b+D)) high scale.attempts scale.few (scale.margin b bound) scale.room
  have pick (w : β) : ∃ k : Key t, w ∈ inputs → mass xs E w ≤ b →
      ∀ z : Key t, (∃ j, P w (F (encode z) j)) → pointsTo k z := by
    by_cases h : w ∈ inputs ∧ mass xs E w ≤ b
    · have r := rare w h.1 (by rw [count]; exact Nat.pow_le_pow_left h.2 _)
      obtain ⟨key,ok⟩ := beats (P := fun i => ∃ j, P w (F i j)) r
      exact ⟨key,fun _ _ => ok⟩
    · exact ⟨(⟨0,Nat.succ_pos _⟩,fun _ => ⟨0,Nat.succ_pos _⟩),
        fun hw hsmall => False.elim (h ⟨hw,hsmall⟩)⟩
  let key (w : β) := Classical.choose (pick w)
  let index (w : β) (z : Key t) := if h : ∃ j, P w (F (encode z) j) then
    Classical.choose h else (⟨0,hs⟩ : Fin s)
  refine ⟨key,fun w z => F (encode z) (index w z),?_,?_,?_⟩
  · exact fun w z i => mem_samples.mp (hF _ _) i
  · intro w hw big z
    have h := hits w hw (by rw [count]; exact Nat.pow_le_pow_left big _) (encode z)
    change P w (F (encode z) (index w z))
    unfold index
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  · intro w hw sm v z all
    exact Classical.choose_spec (pick w) hw sm z ⟨index v z,all⟩

private theorem cut {D l d G u : Nat}
    (xs : List α) (inputs : List β) (E : β → α → Prop)
    (scale : Scales xs.length D l t d G inputs.length) (bound : u+D≤xs.length) :
    ∃ L R : β → Fin l → α, ∀ a ∈ inputs, ∀ b ∈ inputs,
      mass xs E a ≤ u → u+D≤mass xs E b →
      (∀ i, E b (L a i) → E a (L a i)) →
      (∀ i, E b (R b i) → E a (R b i)) → False := by
  let C (w : β) (x : α) := ¬ E w x
  have comp (w : β) : mass xs C w + mass xs E w = xs.length := cnt_neg xs (E w)
  obtain ⟨r,R,_,right,badR⟩ := oneWay xs inputs E scale bound
  obtain ⟨lft,L,_,left,badL⟩ := oneWay (b := xs.length-(u+D)) xs inputs C scale (by omega)
  refine ⟨fun a => L a (r a),fun b => R b (lft b),?_⟩
  intro a ha b hb small large missL missR
  have low := left a ha (by have := comp a; omega) (r a)
  have high := right b hb large (lft b)
  have p := badR a ha small b (lft b) (fun i => missR i (high i))
  have q := badL b hb (by have := comp b; omega) a (r a)
    (fun i h => low i (missL i h))
  obtain ⟨j,hj⟩ := p.1
  exact q.2 j hj

private theorem flatten {a b : Nat} (z : α) (f : Fin a → Fin b → α) :
    ∃ g : Fin (a*b) → α, ∀ i j, g (join i j) = f i j := by
  let P (h : Fin (a*b)) (ij : Fin a × Fin b) := join ij.1 ij.2=h
  let get (h : Fin (a*b)) := if e : ∃ ij, P h ij then
    f (Classical.choose e).1 (Classical.choose e).2 else z
  refine ⟨get,fun i j => ?_⟩
  have e : ∃ ij, P (join i j) ij := ⟨(i,j),rfl⟩
  unfold get
  rw [dite_eq_left e]
  obtain ⟨left,right⟩ := join_inj (show join (Classical.choose e).1 (Classical.choose e).2 =
    join i j from Classical.choose_spec e)
  rw [left,right]

private theorem combine {D l d G w : Nat} (xs : List α) (inputs : List β)
    (E : β → α → Prop) (z : α) (scale : Scales xs.length D l t d G inputs.length)
    (len : xs.length=w*D) :
    ∃ T : β → Fin (2*(w*l)) → α, ∀ a ∈ inputs, ∀ b ∈ inputs,
      (∀ i, E a (T a i) ↔ E b (T a i)) → (∀ i, E a (T b i) ↔ E b (T b i)) →
      mass xs E b < mass xs E a + 2*D := by
  have pieces (j : Fin w) := cut (u := j.val*D) xs inputs E scale
    (by rw [len,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt)
  let L (j : Fin w) := Classical.choose (pieces j)
  let R (j : Fin w) := Classical.choose (Classical.choose_spec (pieces j))
  have pack (a : β) : ∃ v : Fin (2*(w*l)) → α, ∀ (j : Fin w) i,
      v (join (0 : Fin 2) (join j i)) = L j a i ∧ v (join (1 : Fin 2) (join j i)) = R j a i := by
    obtain ⟨left,le⟩ := flatten z (fun j => L j a)
    obtain ⟨right,re⟩ := flatten z (fun j => R j a)
    obtain ⟨v,hv⟩ := flatten z (fun i : Fin 2 => if i.val=0 then left else right)
    exact ⟨v,fun j i => ⟨(hv _ _).trans (le j i),(hv _ _).trans (re j i)⟩⟩
  let T (a : β) := Classical.choose (pack a)
  refine ⟨T,?_⟩
  intro a ha b hb aeq beq
  apply Nat.lt_of_not_ge
  intro far
  have pos := scale.positive
  let v := (mass xs E a + D - 1)/D
  have above : mass xs E a ≤ v*D := by
    have e := Nat.div_add_mod (mass xs E a + D - 1) D
    have h := Nat.mod_lt (mass xs E a + D - 1) pos
    unfold v
    rw [Nat.mul_comm D] at e
    omega
  have below : v*D+D ≤ mass xs E b := by
    have h := Nat.div_mul_le_self (mass xs E a + D - 1) D
    unfold v; omega
  have vb : v<w := by
    have mx : mass xs E b≤w*D := len ▸ cnt_le xs (E b)
    exact Nat.lt_of_mul_lt_mul_right (by omega : v*D<w*D)
  let j : Fin w := ⟨v,vb⟩
  apply Classical.choose_spec (Classical.choose_spec (pieces j)) a ha b hb above below
  · intro i
    have e : T a (join (0 : Fin 2) (join j i))=L j a i := (Classical.choose_spec (pack a) j i).1
    have h := aeq (join (0 : Fin 2) (join j i))
    rw [e] at h; exact h.mpr
  · intro i
    have e : T b (join (1 : Fin 2) (join j i))=R j b i := (Classical.choose_spec (pack b) j i).2
    have h := beq (join (1 : Fin 2) (join j i))
    rw [e] at h; exact h.mpr

private def unary (J : Nat) (is : List (Fin m)) : List (Fin m × Nat) :=
  is.flatMap (fun i => (List.range J).map (fun j => (i,j)))

private def step (a : Fin m → Fin (J+1)) (x : Fin m × Nat) := x.2 < (a x.1).val

private theorem grid_len (is : List (Fin m)) : (unary J is).length=is.length*J := by
  induction is with
  | nil => simp [unary]
  | cons i is ih =>
    unfold unary at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

private theorem stepCount (x y : Nat) : cnt (List.range x) (fun i => i<y) = min x y := by
  induction x with
  | zero => simp [cnt]
  | succ x ih =>
    rw [List.range_succ,cnt_append,ih,cnt_cons]
    have z : cnt [] (fun i => i<y)=0 := rfl
    rw [z]; split <;> omega

private theorem diffMass (a b : Fin m → Fin (J+1)) (ord : ∀ i, (a i).val ≤ (b i).val)
    (is : List (Fin m)) :
    cnt is (fun i => a i≠b i) + mass (unary J is) step a ≤ mass (unary J is) step b := by
  unfold mass unary
  induction is with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    rw [cnt_cons,List.flatMap_cons,cnt_append,cnt_append,cnt_map,cnt_map]
    have e (v : Fin m → Fin (J+1)) :
        cnt (List.range J) (fun j => step v (i,j)) = (v i).val :=
      (stepCount J (v i).val).trans (Nat.min_eq_right (by have := (v i).isLt; omega))
    rw [e,e]
    have := ord i
    split
    · rename_i ne
      have h : (a i).val ≠ (b i).val := fun eq => ne (Fin.ext eq)
      omega
    · omega

theorem grid {D l d G w : Nat} (hm : 0<m)
    (scale : Scales (m*J) D l t d G ((J+1)^m)) (len : m*J=w*D) :
    ∃ T : (Fin m → Fin (J+1)) → Fin (2*(w*l)) → Fin m, Selects T (2*D) := by
  let X := unary J (List.finRange m)
  let V := samples (List.finRange (J+1)) m
  have xlen : X.length=m*J := by simp [X,grid_len]
  have vlen : V.length=(J+1)^m := by simp [V,length_samples]
  have all (a : Fin m → Fin (J+1)) : a ∈ V := mem_samples.mpr (fun _ => by simp)
  obtain ⟨T,h⟩ := combine (t := t) (d := d) (G := G) (l := l) X V step (⟨0,hm⟩,0)
    (by rw [xlen,vlen]; exact scale) (xlen.trans len)
  refine ⟨fun a i => (T a i).1,?_⟩
  intro a b ord left right
  have close := h a (all a) b (all b)
    (fun i => by unfold step; rw [show a (T a i).1 = b (T a i).1 from left i])
    (fun i => by unfold step; rw [show a (T b i).1 = b (T b i).1 from right i])
  have sum := diffMass a b ord (List.finRange m)
  apply covered_of_count hm
  unfold X at close
  omega



/-- Binary search separates any two distinct ranks at a common pivot. -/
private theorem paths (h : Nat) :
    ∃ P : Nat → Fin h → Nat, ∀ x y : Nat, x<y → y<2^h →
      ∃ i, P x i=P y i ∧ x≤P x i ∧ P x i<y := by
  induction h with
  | zero => exact ⟨fun _ _ => 0,by simp; omega⟩
  | succ h ih =>
    obtain ⟨f,hf⟩ := ih
    let c := 2^h
    let next (x : Nat) (i : Fin h) := if x<c then f x i else c+f (x-c) i
    refine ⟨fun x => Fin.cases (c-1) (next x),?_⟩
    intro x y lt top
    rw [Nat.pow_succ] at top
    change y<c*2 at top
    by_cases xl : x<c
    · by_cases yl : y<c
      · obtain ⟨i,hi⟩ := hf _ _ lt yl
        exact ⟨i.succ,by simpa [next,xl,yl] using hi⟩
      · exact ⟨0,by simp; omega⟩
    · have yl : ¬ y<c := by omega
      obtain ⟨i,e,a,b⟩ := hf (x-c) (y-c) (by omega) (by change y-c<c; omega)
      refine ⟨i.succ,?_⟩
      simp only [Fin.cases_succ,next,ite_eq_right xl,ite_eq_right yl]
      omega

/-- The probe at a nonempty cut need only detect a 0-to-1 change.
    The two paths represent the upper and lower rounded ranks. -/
private theorem search {D l d G h : Nat} (xs : List α) (inputs : List β)
    (E : β → α → Prop) (z : α) (scale : Scales xs.length D l t d G inputs.length)
    (len : xs.length<2^h*D) :
    ∃ T : β → Fin (2*(h*l)) → α, ∀ a ∈ inputs, ∀ b ∈ inputs,
      (∀ i, E b (T a i) → E a (T a i)) → (∀ i, E b (T b i) → E a (T b i)) →
      mass xs E b < mass xs E a + 2*D := by
  obtain ⟨P,hP⟩ := paths h
  have pos := scale.positive
  have pieces (j : Nat) : ∃ L R : β → Fin l → α, ∀ a ∈ inputs, ∀ b ∈ inputs,
      mass xs E a ≤ j*D → j*D+D≤mass xs E b →
      (∀ i, E b (L a i) → E a (L a i)) →
      (∀ i, E b (R b i) → E a (R b i)) → False := by
    by_cases valid : j*D+D≤xs.length
    · exact cut xs inputs E scale valid
    · refine ⟨fun _ _ => z,fun _ _ => z,?_⟩
      intro a _ b _ _ high _ _
      exact valid (Nat.le_trans high (cnt_le _ _))
  let L (j : Nat) := Classical.choose (pieces j)
  let R (j : Nat) := Classical.choose (Classical.choose_spec (pieces j))
  let up (a : β) := (mass xs E a+D-1)/D
  let down (a : β) := mass xs E a/D
  have pack (a : β) : ∃ v : Fin (2*(h*l)) → α, ∀ (j : Fin h) i,
      v (join (0 : Fin 2) (join j i)) = L (P (up a) j) a i ∧
      v (join (1 : Fin 2) (join j i)) = R (P (down a) j) a i := by
    obtain ⟨left,le⟩ := flatten z (fun j => L (P (up a) j) a)
    obtain ⟨right,re⟩ := flatten z (fun j => R (P (down a) j) a)
    obtain ⟨v,hv⟩ := flatten z (fun i : Fin 2 => if i.val=0 then left else right)
    exact ⟨v,fun j i => ⟨(hv _ _).trans (le j i),(hv _ _).trans (re j i)⟩⟩
  let T (a : β) := Classical.choose (pack a)
  refine ⟨T,?_⟩
  intro a ha b hb aeq beq
  apply Nat.lt_of_not_ge
  intro far
  have above : mass xs E a ≤ up a*D := by
    have e := Nat.div_add_mod (mass xs E a+D-1) D
    have s := Nat.mod_lt (mass xs E a+D-1) pos
    unfold up; rw [Nat.mul_comm D] at e; omega
  have lt : up a<down b := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.succ_mul]
    have e := Nat.div_mul_le_self (mass xs E a+D-1) D
    unfold up; omega
  have bound : down b<2^h := (Nat.div_lt_iff_lt_mul pos).mpr
    (Nat.lt_of_le_of_lt (cnt_le xs (E b)) len)
  obtain ⟨j,same,low,high⟩ := hP _ _ lt bound
  have below : P (up a) j*D+D ≤ mass xs E b := by
    rw [← Nat.succ_mul]
    exact (Nat.le_div_iff_mul_le pos).mp high
  apply Classical.choose_spec (Classical.choose_spec (pieces (P (up a) j))) a ha b hb
    (Nat.le_trans above (Nat.mul_le_mul_right _ low)) below
  · intro i
    have e : T a (join (0 : Fin 2) (join j i))=L (P (up a) j) a i :=
      (Classical.choose_spec (pack a) j i).1
    have v := aeq (join (0 : Fin 2) (join j i))
    rw [e] at v; exact v
  · intro i
    have e : T b (join (1 : Fin 2) (join j i))=R (P (down b) j) b i :=
      (Classical.choose_spec (pack b) j i).2
    have v := beq (join (1 : Fin 2) (join j i))
    rw [e,← same] at v; exact v

def height (A : Fin m → Fin (J+1)) (is : List (Fin m)) : Nat :=
  (is.map (fun i => (A i).val)).sum

theorem height_cons (A : Fin m → Fin (J+1)) (i : Fin m) (is : List (Fin m)) :
    height A (i::is) = (A i).val + height A is := by simp [height]

private theorem height_eq (A : Fin m → Fin (J+1)) (is : List (Fin m)) :
    mass (unary J is) step A = height A is := by
  unfold mass unary
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,cnt_append,cnt_map,ih,height_cons]
    have e : cnt (List.range J) (fun j => step A (i,j)) = (A i).val :=
      (stepCount J (A i).val).trans (Nat.min_eq_right (by have := (A i).isLt; omega))
    rw [e]

/-- One unit of rounding error is allowed at every queried position. -/
def Tolerant (T : (Fin m → Fin (J+1)) → Fin L → Fin m) (D : Nat) :=
  ∀ A B, (∀ j, (B (T A j)).val ≤ (A (T A j)).val + 1) →
    (∀ j, (B (T B j)).val ≤ (A (T B j)).val + 1) →
    height B (List.finRange m) < height A (List.finRange m) + m + 2*D

theorem tolerantGrid {D l d G h : Nat} (hm : 0<m)
    (scale : Scales (m*J) D l t d G ((J+1)^m)) (len : m*J<2^h*D) :
    ∃ T : (Fin m → Fin (J+1)) → Fin (2*(2*(h*l))) → Fin m, Tolerant T D := by
  let X := unary J (List.finRange m)
  let V := samples (List.finRange (J+1)) m
  have xlen : X.length=m*J := by simp [X,grid_len]
  have vlen : V.length=(J+1)^m := by simp [V,length_samples]
  have all (a : Fin m → Fin (J+1)) : a ∈ V := mem_samples.mpr (fun _ => by simp)
  obtain ⟨T,ok⟩ := search (t := t) (d := d) (G := G) (l := l) (h := h) X V step (⟨0,hm⟩,0)
    (by rw [xlen,vlen]; exact scale) (by rw [xlen]; exact len)
  let up (a : Fin m → Fin (J+1)) (i : Fin m) : Fin (J+1) :=
    ⟨min J ((a i).val+1),by omega⟩
  have gap (a : Fin m → Fin (J+1)) (is : List (Fin m)) :
      height (up a) is ≤ height a is+is.length := by
    induction is with
    | nil => exact Nat.le_refl 0
    | cons i is ih =>
      rw [height_cons,height_cons,List.length_cons]
      have le : (up a i).val ≤ (a i).val+1 := Nat.min_le_right _ _
      omega
  let probe (a : Fin m → Fin (J+1)) (b : Fin 2) (i : Fin (2*(h*l))) :=
    (T (if b.val=0 then up a else a) i).1
  let pack a := flatten (⟨0,hm⟩ : Fin m) (probe a)
  let F a := Classical.choose (pack a)
  refine ⟨F,?_⟩
  intro a b left right
  have lift (x : Fin m × Nat) (v : (b x.1).val ≤ (a x.1).val + 1) :
      step b x → step (up a) x := by
    have := (b x.1).isLt
    unfold step up; simp; omega
  have close : mass X step b < mass X step (up a)+2*D := by
    apply ok _ (all _) _ (all _)
    · intro i
      apply lift
      have e : F a (join (0 : Fin 2) i)=(T (up a) i).1 := Classical.choose_spec (pack a) _ _
      rw [← e]; exact left _
    · intro i
      apply lift
      have e : F b (join (1 : Fin 2) i)=(T b i).1 := Classical.choose_spec (pack b) _ _
      rw [← e]; exact right _
  unfold X at close
  rw [height_eq,height_eq] at close
  have bound := gap a (List.finRange m)
  rw [List.length_finRange] at bound
  omega

#print axioms grid
#print axioms tolerantGrid
end PathWeaverFormal.GridSelection
