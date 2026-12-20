import PathWeaverFormal.ResidueBins

/-!
After shifted reduction, scale the squared norm by w². A medium step
contributes two units to the outer-minus-inner energy difference. A
selected block needs only a coarse copy of its residues.
-/
namespace PathWeaverFormal.CoarseEnergy
open Classical FiniteTables GridSelection ResidueBins DigitPalette
variable {m n k w L D : Nat}

def levels (n k : Nat) := n*(k*16)^2
def alphabet (n k : Nat) := k*16*(2*n)
def stride (n w : Nat) := w/(2*n)+1

private theorem scaleEq (n k w : Nat) : n*(width k w)^2=levels n k*w^2 := by
  unfold levels width
  rw [← Nat.mul_assoc,Nat.mul_pow (k*16),Nat.mul_assoc n]

private theorem cell_lt (hn : 0<n) {x : Nat} (lt : x<width k w) :
    x/stride n w < alphabet n k := by
  rw [Nat.div_lt_iff_lt_mul (show 0<stride n w from Nat.succ_pos _)]
  have le := Nat.div_add_mod w (2*n)
  have rem := Nat.mod_lt w (by omega : 0<2*n)
  have bound : w≤2*n*stride n w := by unfold stride; rw [Nat.mul_succ]; omega
  unfold alphabet; unfold width at lt
  rw [← Nat.mul_assoc] at lt
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ bound)

private theorem cell_close {x y : Nat} (hn : 0<n)
    (same : x/stride n w = y/stride n w) :
    2*n*gap x y ≤ w := by
  have ax := Nat.div_add_mod x (stride n w)
  have by' := Nat.div_add_mod y (stride n w)
  rw [same] at ax
  have u : x%stride n w < stride n w := Nat.mod_lt _ (Nat.succ_pos _)
  have v : y%stride n w < stride n w := Nat.mod_lt _ (Nat.succ_pos _)
  have small : gap x y < stride n w := by unfold gap; omega
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by omega : 0<2*n)).mp (Nat.le_of_lt_succ small)

private theorem four {a b c d : Nat} (line : a+c=2*b ∧ b+d=2*c) :
    a^2+d^2 = b^2+c^2+4*(gap b c)^2 := by
  by_cases le : b≤c
  · have h₁ : c=b+gap b c := by unfold gap; omega
    have h₂ : b=a+gap b c := by unfold gap; omega
    have h₃ : d=c+gap b c := by unfold gap; omega
    grind only
  · have h₁ : b=c+gap b c := by unfold gap; omega
    have h₂ : c=d+gap b c := by unfold gap; omega
    have h₃ : a=b+gap b c := by unfold gap; omega
    grind only

def sqSum {α : Type} (x : α → Nat) (xs : List α) := (xs.map (fun i => x i ^ 2)).sum

private theorem sq_cons {α : Type} (x : α → Nat) (i : α) (xs : List α) :
    sqSum x (i::xs) = x i ^ 2 + sqSum x xs := by simp [sqSum]

private theorem sq_bound {α : Type} {x : α → Nat} {B : Nat} (small : ∀ i, x i ≤ B)
    (xs : List α) : sqSum x xs ≤ xs.length*B^2 := by
  induction xs with
  | nil => simp [sqSum]
  | cons i xs ih =>
    rw [sq_cons,List.length_cons,Nat.succ_mul]
    have := Nat.pow_le_pow_left (small i) 2
    omega

private theorem sq_line {α : Type} {a b c d : α → Nat}
    (line : ∀ j, a j+c j=2*b j ∧ b j+d j=2*c j) (xs : List α) :
    sqSum a xs+sqSum d xs =
      sqSum b xs+sqSum c xs+4*sqSum (fun j => gap (b j) (c j)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [sq_cons]
    have := four (line i)
    omega

private theorem sq_many {α : Type} {v : α → Nat} {P : α → Prop}
    (large : ∀ i, P i → w ≤ v i) (xs : List α) :
    cnt xs P*w^2 ≤ sqSum v xs := by
  induction xs with
  | nil => simp [cnt,sqSum]
  | cons i xs ih =>
    rw [cnt_cons,sq_cons,Nat.add_mul]
    split
    · rename_i h
      have := Nat.pow_le_pow_left (large i h) 2
      omega
    · omega

private theorem sq_few {v : Fin n → Nat} (hn : 0<n)
    (small : ∀ j, 2*n*v j ≤ w) :
    2*sqSum v (List.finRange n) ≤ w^2 := by
  have q : 0<2*n := by omega
  have bound (xs : List (Fin n)) : 2*n*sqSum v xs ≤ xs.length*w^2 := by
    induction xs with
    | nil => simp [sqSum]
    | cons i xs ih =>
      have le : v i ≤ w := Nat.le_trans (Nat.le_mul_of_pos_left _ q) (small i)
      have top := Nat.mul_le_mul (small i) le
      rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_two] at top
      rw [sq_cons,Nat.mul_add,List.length_cons,Nat.succ_mul xs.length]
      omega
  have h := bound (List.finRange n)
  rw [List.length_finRange,Nat.mul_comm 2,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h hn

private theorem floors {a b c d u P E F : Nat} (pos : 0<P)
    (eq : a+d=b+c+4*u) (ha : a/P=F) (hb : b/P=E) (hc : c/P=E) (hd : d/P=F) :
    (∀ t, t*P≤u → E+2*t ≤ F) ∧ (2*u≤P → F≤E+1) := by
  have a₁ := Nat.div_mul_le_self a P
  have b₁ := Nat.div_mul_le_self b P
  have c₁ := Nat.div_mul_le_self c P
  have d₁ := Nat.div_mul_le_self d P
  have a₂ := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (a/P))
  have b₂ := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (b/P))
  have c₂ := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (c/P))
  have d₂ := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (d/P))
  simp only [ha,hb,hc,hd,Nat.succ_mul] at a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
  constructor
  · intro t ht
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    rw [Nat.succ_mul F,Nat.add_mul,Nat.mul_assoc 2]
    omega
  · intro small
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := P)
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

abbrev Row (n k w : Nat) := Fin n → Fin (width k w)
def value (x : Row n k w) (i : Fin n) := (x i).val

def energy (hw : 0<w) (x : Row n k w) : Fin (levels n k+1) :=
  ⟨sqSum (value x) (List.finRange n)/w^2,by
    have u := sq_bound (x := value x) (fun i => Nat.le_of_lt (x i).isLt) (List.finRange n)
    rw [List.length_finRange,scaleEq] at u
    have hp := Nat.pow_pos hw (n := 2)
    exact Nat.lt_succ_of_le ((Nat.div_le_iff_le_mul hp).mpr (by omega))⟩

def sketch (hn : 0<n) (x : Row n k w) : Fin ((alphabet n k)^n) :=
  word n (fun i => ⟨(x i).val/stride n w,cell_lt hn (x i).isLt⟩)

theorem row_estimate (hn : 0<n) (hw : 0<w) (a b c d : Row n k w)
    (line : ∀ j, value a j+value c j=2*value b j ∧ value b j+value d j=2*value c j)
    (outer : energy hw a=energy hw d) (inner : energy hw b=energy hw c)
    (P : Fin n → Prop) (steps : ∀ j, P j → w ≤ gap (value b j) (value c j)) :
    (energy hw b).val + 2*cnt (List.finRange n) P ≤ (energy hw a).val ∧
    (sketch hn a=sketch hn d ∨ sketch hn b=sketch hn c →
      (energy hw a).val ≤ (energy hw b).val+1) := by
  let v j := gap (value b j) (value c j)
  have e (x : Row n k w) : sqSum (value x) (List.finRange n)/w^2 = (energy hw x).val := rfl
  obtain ⟨many,few⟩ := floors (Nat.pow_pos hw) (sq_line line (List.finRange n))
    (e a) (e b) ((e c).trans (congrArg Fin.val inner.symm)) ((e d).trans (congrArg Fin.val outer.symm))
  refine ⟨many _ (sq_many steps _),fun same => few (sq_few hn ?_)⟩
  intro j
  have small {x y : Row n k w} (h : sketch hn x=sketch hn y) :
      2*n*gap (value x j) (value y j) ≤ w :=
    cell_close hn (congrArg Fin.val (congrFun (word_inj n h) j))
  rcases same with h|h
  · apply Nat.le_trans _ (small h)
    apply Nat.mul_le_mul_left
    have := line j
    unfold gap
    omega
  · exact small h

private theorem count_rows (P : Fin (m*n) → Prop) :
    cnt (List.finRange (m*n)) P ≤
      cnt ((List.finRange m).flatMap (fun i => (List.finRange n).map (join i))) P := by
  unfold cnt
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro i hi
  obtain ⟨_,yes⟩ := List.mem_filter.mp hi
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ?_,yes⟩
  have hn : 0<n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  let b : Fin m := ⟨i.val/n,(Nat.div_lt_iff_lt_mul hn).mpr i.isLt⟩
  let j : Fin n := ⟨i.val%n,Nat.mod_lt _ hn⟩
  refine ⟨b,by simp,List.mem_map.mpr ⟨j,by simp,Fin.ext ?_⟩⟩
  change i.val%n+i.val/n*n=i.val
  rw [Nat.mul_comm (i.val/n) n,Nat.mod_add_div]

private theorem tally {A B : Fin m → Fin (levels n k+1)} (P : Fin (m*n) → Prop)
    (rows : ∀ i, (A i).val+2*cnt (List.finRange n) (fun j => P (join i j)) ≤ (B i).val) :
    height A (List.finRange m) + 2*cnt (List.finRange (m*n)) P ≤ height B (List.finRange m) := by
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (count_rows P)) _)
  generalize List.finRange m = is
  induction is with
  | nil => simp [height,cnt]
  | cons i is ih =>
    rw [height_cons,height_cons,List.flatMap_cons,cnt_append,cnt_map]
    have := rows i
    omega

def cost (m n k L : Nat) := (levels n k+1)^m*((alphabet n k)^n)^L

/-- The stored data are the energy vector and the selected rounded rows. -/
theorem label (hk : 0<k) (hn : 0<n) (hw : 0<w) (i : Fin k)
    {T : (Fin m → Fin (levels n k+1)) → Fin L → Fin m} (sel : Tolerant T D) :
    ∃ f : (Fin (m*n) → Nat) → Fin (cost m n k L),
      ∀ a b c d : Fin (m*n) → Nat, (∀ j, a j+c j=2*b j ∧ b j+d j=2*c j) →
      (∀ j, bucket w i (a j)=bucket w i (d j)) → f a=f d → f b=f c →
      2*cnt (List.finRange (m*n)) (fun j => w≤gap (b j) (c j) ∧ gap (b j) (c j)<2*w) < m+2*D := by
  let arr (x : Fin (m*n) → Nat) (q : Fin m) (j : Fin n) : Fin (width k w) :=
    ⟨residue w i (x (join q j)),Nat.mod_lt _ (width_pos hk hw)⟩
  let E (x) (q : Fin m) := energy hw (arr x q)
  let save (x) (j : Fin L) := sketch hn (arr x (T (E x) j))
  let f x := join (word m (E x)) (word L (save x))
  have readEq {x y} (h : f x=f y) :
      E x=E y ∧ ∀ j, sketch hn (arr x (T (E x) j))=sketch hn (arr y (T (E x) j)) := by
    obtain ⟨u,v⟩ := join_inj h
    have eq := word_inj m u
    refine ⟨eq,fun j => ?_⟩
    have s := congrFun (word_inj L v) j
    unfold save at s
    rwa [← eq] at s
  refine ⟨f,?_⟩
  intro a b c d line bins outer inner
  obtain ⟨o,so⟩ := readEq outer
  obtain ⟨e,se⟩ := readEq inner
  let P (j : Fin (m*n)) := w≤gap (b j) (c j) ∧ gap (b j) (c j)<2*w
  have rows (q : Fin m) := row_estimate hn hw (arr a q) (arr b q) (arr c q) (arr d q)
    (fun j => interpolate hw i (line (join q j)) (bins (join q j)))
    (congrFun o q) (congrFun e q) (fun j => P (join q j))
    (fun j h => Nat.le_trans h.1 (Nat.le_of_eq (retain hw i (line (join q j)) (bins _) h.2).symm))
  have low := tally (A := E b) (B := E a) P (fun q => (rows q).1)
  have high := sel (E b) (E a) (fun j => (rows _).2 (Or.inr (se j)))
    (fun j => (rows _).2 (Or.inl (so j)))
  change 2*cnt (List.finRange (m*n)) P < m+2*D
  omega

#print axioms label
end PathWeaverFormal.CoarseEnergy
