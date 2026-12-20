import PathWeaverFormal.PowerMean

/-!
Sampling rectangles. Each side keeps a row if all tests on that side
pass. The same tuple of tests is used on both sides.
-/
namespace PathWeaverFormal.Sift
open Classical Shell FiniteTables Empirical
variable {α β σ : Type} {a b v : Nat}

noncomputable def pick (xs : List α) (P : α → Prop) : List α :=
  xs.filter (fun x => decide (P x))

theorem picked {xs : List α} {x : α} {P : α → Prop} :
    x ∈ pick xs P ↔ x ∈ xs ∧ P x := by simp [pick]

theorem length_pick (xs : List α) (P : α → Prop) :
    (pick xs P).length = cnt xs P := rfl

theorem sub_pick (xs : List α) (P : α → Prop) : pick xs P ⊆ xs :=
  fun _ h => (picked.mp h).1

theorem nodup_pick {xs : List α} (P : α → Prop) (h : xs.Nodup) :
    (pick xs P).Nodup := h.filter _

theorem pick_cons (x : α) (xs : List α) (P : α → Prop) :
    pick (x::xs) P=if P x then x::pick xs P else pick xs P := by
  by_cases h : P x <;> simp [pick,h]

theorem sum_pick (xs : List α) (P : α → Prop) (f : α → Nat) :
    total (pick xs P) f=total xs (fun x => if P x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pick_cons,total_cons]
    by_cases h : P x <;> simp [h,ih,total_cons]

def grid (xs : List α) (ys : List β) := xs.flatMap fun x => ys.map (fun y => (x,y))

theorem grid_total (xs : List α) (ys : List β) (f : α × β → Nat) :
    total (grid xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have add (ps rs : List (α × β)) : total (ps++rs) f=total ps f+total rs f := by
      simp [total]
    rw [show grid (x::xs) ys=ys.map (x,·) ++ grid xs ys from List.flatMap_cons,
      add,ih,total_cons]
    simp [total,Function.comp_def]

theorem grid_length (xs : List α) (ys : List β) :
    (grid xs ys).length = xs.length*ys.length := by
  simpa [total_const] using (grid_total xs ys (fun _ => 1))

theorem grid_mem {xs : List α} {ys : List β} {p : α × β} :
    p ∈ grid xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by cases p;simp [grid]

theorem pick_grid (xs : List α) (ys : List β) (P : α → Prop) (Q : β → Prop) :
    pick (grid xs ys) (fun p => P p.1 ∧ Q p.2) = grid (pick xs P) (pick ys Q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have add (ps rs : List (α × β)) (h : α × β → Prop) :
        pick (ps++rs) h=pick ps h++pick rs h := by simp [pick]
    rw [show grid (x::xs) ys=ys.map (x,·) ++ grid xs ys from List.flatMap_cons,
      add,ih,pick_cons]
    by_cases h : P x <;> simp [h,pick,grid,List.filter_map,Function.comp_def]

theorem weighted (ps : List α) (ts : List β) (P : α → β → Prop) (f : α → Nat) :
    total ts (fun s => total (pick ps (fun x => P x s)) f) =
      total ps (fun x => f x*cnt ts (P x)) := by
  simp only [sum_pick,indicator,← total_mul]
  rw [sum_swap]
  apply Nat.le_antisymm <;> apply total_mono <;> intro x <;>
    apply total_mono <;> intro y <;> by_cases e : P x y <;> simp [e]

theorem sum_eq (xs : List α) (f g : α → Nat) (eq : ∀ x ∈ xs, f x=g x) :
    total xs f=total xs g :=
  Nat.le_antisymm (sum_on _ _ _ (fun x h => Nat.le_of_eq (eq x h)))
    (sum_on _ _ _ (fun x h => Nat.le_of_eq (eq x h).symm))

def kept (P : α → σ → Prop) (s : Fin v → σ) (x : α) := ∀ i, P x (s i)

def survive (P : α → σ → Prop) (Q : β → σ → Prop) (p : α × β) (s : Fin v → σ) :=
  kept P s p.1 ∧ kept Q s p.2

noncomputable def joint (ss : List σ) (P : α → σ → Prop)
    (Q : β → σ → Prop) (p : α × β) :=
  cnt ss (fun i => P p.1 i ∧ Q p.2 i)

noncomputable def rects (xs : List α) (ys : List β)
    (P : α → σ → Prop) (Q : β → σ → Prop) (s : Fin v → σ) :=
  grid (pick xs (kept P s)) (pick ys (kept Q s))

theorem trials (xs : List α) (ss : List σ) (P : α → σ → Prop)
    (uniform : ∀ x ∈ xs, cnt ss (P x) = a) (v : Nat) :
    total (samples ss v) (fun s => cnt xs (kept P s)) = xs.length*a^v := by
  rw [← count_swap xs _ (fun x s => kept P s x),← total_const]
  apply sum_eq
  intro x hx
  exact (cnt_all ss (P x) v).trans (congrArg (· ^ v) (uniform x hx))

theorem hits (ss : List σ) (P : α → σ → Prop) (Q : β → σ → Prop)
    (v : Nat) (p : α × β) :
    cnt (samples ss v) (survive P Q p)=joint ss P Q p^v := by
  unfold joint
  rw [← cnt_all]
  exact cnt_congr _ (fun _ _ => ⟨fun ⟨h,t⟩ i => ⟨h i,t i⟩,
    fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩⟩)

theorem weights (xs : List α) (ys : List β) (ts : List (Fin v → σ))
    (P : α → σ → Prop) (Q : β → σ → Prop) (f : α × β → Nat) :
    total ts (fun s => total (rects xs ys P Q s) f) =
      total (grid xs ys) (fun p => f p*cnt ts (survive P Q p)) := by
  unfold rects
  simp only [← pick_grid]
  exact weighted _ _ _ _

theorem pairs (xs : List α) (ys : List β) (ts : List (Fin v → σ))
    (P : α → σ → Prop) (Q : β → σ → Prop) :
    total ts (fun s => (rects xs ys P Q s).length) =
      total (grid xs ys) (fun p => cnt ts (survive P Q p)) := by
  simpa only [total_const,Nat.mul_one,Nat.one_mul] using weights xs ys ts P Q (fun _ => 1)

def Large (a b v n k : Nat) := n*a^v ≤ 4*b^v*k

def Eligible (xs : List α) (ys : List β) (P : α → σ → Prop)
    (Q : β → σ → Prop) (a b : Nat) (s : Fin v → σ) :=
  Large a b v xs.length (cnt xs (kept P s)) ∧
  Large a b v ys.length (cnt ys (kept Q s))

noncomputable def trialsKept (xs : List α) (ys : List β) (ss : List σ)
    (P : α → σ → Prop) (Q : β → σ → Prop) (a b v : Nat) :=
  pick (samples ss v) (Eligible xs ys P Q a b)

def moment (xs : List α) (ys : List β) (f : α × β → Nat) (v : Nat) :=
  total (grid xs ys) (fun p => f p^v)

theorem large_pos {n k : Nat} (pa : 0<a) (pn : 0<n)
    (h : Large a b v n k) : 0<k := by
  have := Nat.mul_pos pn (Nat.pow_pos (n := v) pa)
  unfold Large at h
  by_cases z : k=0
  · rw [z,Nat.mul_zero] at h;omega
  · omega

theorem kept_pairs (xs : List α) (ys : List β) (ss : List σ)
    (P : α → σ → Prop) (Q : β → σ → Prop)
    (left : ∀ x ∈ xs, cnt ss (P x)=a) (right : ∀ y ∈ ys, cnt ss (Q y)=a)
    (pos : 0<b)
    (start : xs.length*ys.length*(a^v*a^v) ≤ b^v*moment xs ys (joint ss P Q) v) :
    moment xs ys (joint ss P Q) v ≤
      2*total (trialsKept xs ys ss P Q a b v) (fun s => (rects xs ys P Q s).length) := by
  let ts := samples ss v
  let X := fun s : Fin v → σ => cnt xs (kept P s)
  let Y := fun s : Fin v → σ => cnt ys (kept Q s)
  let pairsAt := fun s : Fin v → σ => (rects xs ys P Q s).length
  let ok := Eligible (v := v) xs ys P Q a b
  let M := moment xs ys (joint ss P Q) v
  have all : total ts pairsAt=M := by
    unfold pairsAt M moment ts
    rw [pairs]
    simp only [hits]
  have fee (s) : 4*b^v*pairsAt s ≤ 4*b^v*(if ok s then pairsAt s else 0)
      + (xs.length*a^v)*Y s + (ys.length*a^v)*X s := by
    by_cases h : ok s
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      have eq : pairsAt s = X s*Y s :=
        grid_length (pick xs (kept P s)) (pick ys (kept Q s))
      rw [eq,← Nat.mul_assoc (4*b^v)]
      by_cases l : Large a b v xs.length (X s)
      · have r : ys.length*a^v ≥ 4*b^v*Y s :=
          Nat.le_of_not_ge (fun r => h ⟨l,r⟩)
        rw [Nat.mul_right_comm _ (X s)]
        exact Nat.le_trans (Nat.mul_le_mul_right _ r) (Nat.le_add_left _ _)
      · have u : xs.length*a^v ≥ 4*b^v*X s := Nat.le_of_not_ge l
        rw [Nat.mul_zero,Nat.zero_add]
        exact Nat.le_trans (Nat.mul_le_mul_right _ u) (Nat.le_add_right _ _)
  have raw := total_mono ts fee
  rw [total_mul,all,total_add,total_add,total_mul,← sum_pick,total_mul,total_mul,
    show total ts X=xs.length*a^v from trials _ _ _ left v,
    show total ts Y=ys.length*a^v from trials _ _ _ right v] at raw
  let R := total (pick ts ok) pairsAt
  have cap : 4*b^v*M ≤ 4*b^v*R + b^v*M + b^v*M := by
    apply Nat.le_trans raw
    apply Nat.add_le_add
    · apply Nat.add_le_add (Nat.le_refl _)
      apply Nat.le_trans _ start
      exact Nat.le_of_eq (by ac_rfl)
    · apply Nat.le_trans _ start
      exact Nat.le_of_eq (by ac_rfl)
  change M≤2*R
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := v) pos)
  rw [Nat.mul_left_comm]
  rw [Nat.mul_assoc 4,Nat.mul_assoc 4] at cap
  omega

#print axioms kept_pairs
end PathWeaverFormal.Sift
