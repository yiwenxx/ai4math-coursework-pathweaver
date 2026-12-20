import Init

/-!
Integer counting for the two-sided selector. A list is a finite sampling
space, with multiplicities. No measure theory or real exponentials are used.
-/
namespace PathWeaverFormal.FiniteTables
open Classical
variable {α β : Type} {n m t : Nat}

noncomputable def cnt (xs : List α) (P : α → Prop) : Nat :=
  (xs.filter (fun x => decide (P x))).length

theorem cnt_cons (x : α) (xs : List α) (P : α → Prop) :
    cnt (x::xs) P = cnt xs P + if P x then 1 else 0 := by
  by_cases h : P x <;> simp [cnt,h]

theorem cnt_le (xs : List α) (P : α → Prop) : cnt xs P ≤ xs.length :=
  List.length_filter_le _ _

theorem cnt_mono {xs : List α} {P Q : α → Prop} (le : ∀ x ∈ xs, P x → Q x) :
    cnt xs P ≤ cnt xs Q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [cnt_cons,cnt_cons]
    have := le x (by simp)
    exact Nat.add_le_add (ih (fun y hy => le y (by simp [hy]))) (by split <;> split <;> grind)

theorem cnt_or (xs : List α) (P Q : α → Prop) :
    cnt xs (fun x => P x ∨ Q x) ≤ cnt xs P + cnt xs Q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [cnt_cons,cnt_cons,cnt_cons]
    by_cases p : P x <;> by_cases q : Q x <;> simp [p,q] <;> omega

theorem cnt_union (xs : List α) (ys : List β) (P : β → α → Prop)
    {a b : Nat} (h : ∀ y ∈ ys, a * cnt xs (P y) ≤ b) :
    a * cnt xs (fun x => ∃ y ∈ ys, P y x) ≤ ys.length * b := by
  induction ys with
  | nil =>
    clear h
    induction xs <;> simp_all [cnt]
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (ys.length*b)]
    apply Nat.le_trans _ (Nat.add_le_add hy ht)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (cnt_or xs (P y) (fun x => ∃ z ∈ ys, P z x))
    apply cnt_mono
    rintro x _ ⟨z,hz,hz'⟩
    rcases List.mem_cons.mp hz with rfl|t'
    · exact Or.inl hz'
    · exact Or.inr ⟨z,t',hz'⟩

theorem cnt_neg (xs : List α) (P : α → Prop) :
    cnt xs (fun x => ¬P x) + cnt xs P = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cnt_cons,cnt_cons,List.length_cons]
    by_cases p : P x <;> simp [p] <;> omega

theorem cnt_const (xs : List α) (P : Prop) :
    cnt xs (fun _ => P) = if P then xs.length else 0 := by
  by_cases h : P <;> induction xs <;> simp_all [cnt]

theorem cnt_append (xs ys : List α) (P : α → Prop) :
    cnt (xs++ys) P = cnt xs P + cnt ys P := by simp [cnt]

theorem cnt_map (xs : List α) (f : α → β) (P : β → Prop) :
    cnt (xs.map f) P = cnt xs (fun x => P (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,cnt_cons,cnt_cons,ih]

/-- All ordered samples with replacement. -/
def samples (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => xs.flatMap (fun x => (samples xs n).map (fun v => Fin.cases x v))

theorem length_samples (xs : List α) (n : Nat) : (samples xs n).length = xs.length^n := by
  induction n with
  | zero => simp [samples]
  | succ n ih =>
    rw [samples,Nat.pow_succ',← ih]
    generalize samples xs n = ys
    clear ih
    induction xs with
    | nil => simp
    | cons x xs h => simp [h,Nat.succ_mul,Nat.add_comm]

theorem mem_samples {xs : List α} {v : Fin n → α} :
    v ∈ samples xs n ↔ ∀ i, v i ∈ xs := by
  induction n with
  | zero =>
    have eq : v = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [samples,eq]
  | succ n ih =>
    rw [samples,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩ i
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact Fin.cases hx (ih.mp hw) i
    · intro h
      refine ⟨_,h 0,List.mem_map.mpr ⟨fun i => v i.succ,ih.mpr (fun i => h _),?_⟩⟩
      funext i
      cases i using Fin.cases <;> rfl

theorem rect (xs : List α) (ys : List (Fin n → α)) (P : α → Prop)
    (Q : (Fin n → α) → Prop) (R : (Fin (n+1) → α) → Prop)
    (eq : ∀ x v, R (Fin.cases x v) ↔ P x ∧ Q v) :
    cnt (xs.flatMap (fun x => ys.map (fun v => Fin.cases x v))) R = cnt xs P * cnt ys Q := by
  induction xs with
  | nil => simp [cnt]
  | cons x xs ih =>
    rw [List.flatMap_cons,cnt_append,cnt_map,ih,cnt_cons]
    by_cases h : P x
    · simp only [eq,h,true_and,ite_true,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    · simp only [eq,h,false_and,cnt_const,ite_false,Nat.add_zero,Nat.zero_add]

theorem cnt_all (xs : List α) (P : α → Prop) (n : Nat) :
    cnt (samples xs n) (fun v => ∀ i, P (v i)) = (cnt xs P)^n := by
  induction n with
  | zero => simp [samples,cnt]
  | succ n ih =>
    rw [samples,Nat.pow_succ',← ih]
    apply rect
    intro x v
    exact ⟨fun h => ⟨h 0,fun i => h i.succ⟩,fun h i => Fin.cases h.1 h.2 i⟩

theorem cnt_any (xs : List α) (P : α → Prop) (n : Nat) :
    cnt (samples xs n) (fun v => ∃ i, P (v i)) ≤ n * cnt xs P * xs.length^(n-1) := by
  induction n with
  | zero => simp [samples,cnt]
  | succ n ih =>
    let A (v : Fin (n+1) → α) := P (v 0)
    let B (v : Fin (n+1) → α) := ∃ j : Fin n, P (v j.succ)
    refine Nat.le_trans (m := cnt (samples xs (n+1)) A + cnt (samples xs (n+1)) B) ?_ ?_
    · apply Nat.le_trans _ (cnt_or _ A B)
      apply cnt_mono
      rintro v _ ⟨i,h⟩
      cases i using Fin.cases with
      | zero => exact Or.inl h
      | succ j => exact Or.inr ⟨j,h⟩
    · rw [samples,rect xs _ P (fun _ => True) A (by simp [A]),
        rect xs _ (fun _ => True) (fun v => ∃ j, P (v j)) B (by simp [B]),
        cnt_const,cnt_const,length_samples,Nat.succ_mul,Nat.add_mul,Nat.add_comm (n*cnt xs P*_),Nat.add_sub_cancel]
      simp only [ite_true]
      apply Nat.add_le_add_left
      apply Nat.le_trans (Nat.mul_le_mul_left xs.length ih)
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel,Nat.pow_succ xs.length n]
        exact Nat.le_of_eq (by ac_rfl)

noncomputable def successes (v : Fin n → α) (P : α → Prop) := cnt (List.finRange n) (fun i => P (v i))

private theorem pow_step (x a t : Nat) :
    x^(t+1) + a*x^t ≤ (x+a)^(t+1) := by
  rw [Nat.pow_succ',← Nat.add_mul]
  rw [Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Union bound for t successes. The common denominator is kept on the left. -/
theorem tail (xs : List α) (P : α → Prop) (n t : Nat) :
    cnt (samples xs n) (fun v => t ≤ successes v P) * xs.length^t ≤
      xs.length^n * (n * cnt xs P)^t := by
  induction n generalizing t with
  | zero => cases t <;> simp [samples,successes,cnt]
  | succ n ih =>
    cases t with
    | zero => simp [cnt_const,length_samples]
    | succ t =>
      let A (v : Fin (n+1) → α) := t+1 ≤ successes (fun i : Fin n => v i.succ) P
      let B (v : Fin (n+1) → α) := P (v 0) ∧ t ≤ successes (fun i : Fin n => v i.succ) P
      have le : cnt (samples xs (n+1)) (fun v => t+1≤successes v P) ≤
          cnt (samples xs (n+1)) A + cnt (samples xs (n+1)) B := by
        apply Nat.le_trans _ (cnt_or _ A B)
        apply cnt_mono
        intro v _ h
        unfold A B successes at *
        rw [List.finRange_succ,cnt_cons,cnt_map] at h
        by_cases hp : P (v 0)
        · rw [ite_eq_left hp] at h
          exact Or.inr ⟨hp,Nat.le_of_succ_le_succ h⟩
        · rw [ite_eq_right hp,Nat.add_zero] at h
          exact Or.inl h
      rw [samples,rect xs _ (fun _ => True) (fun v => t+1 ≤ successes v P) A (by simp [A]),
        rect xs _ P (fun v => t ≤ successes v P) B (by simp [B]),cnt_const,ite_true] at le
      apply Nat.le_trans (Nat.mul_le_mul_right _ le)
      rw [Nat.add_mul,Nat.succ_mul n, Nat.pow_succ' (m := xs.length) (n := n)]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pow_step (n*cnt xs P) (cnt xs P) t))
      rw [Nat.mul_add]
      apply Nat.add_le_add
      · rw [Nat.mul_assoc,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (ih _)
      · rw [Nat.pow_succ' (m := xs.length) (n := t)]
        apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (xs.length*cnt xs P) (ih t)) _)
        · exact Nat.le_of_eq (by ac_rfl)
        · exact Nat.le_of_eq (by ac_rfl)

private theorem grow (x y k : Nat) :
    x^(k+1) + (k+1)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u := Nat.mul_le_mul_right x ih
    have v := Nat.mul_le_mul_right y (Nat.pow_le_pow_left (by omega : x≤x+y) (k+1))
    rw [Nat.pow_succ (x+y) (k+1),Nat.mul_add]
    apply Nat.le_trans _ (Nat.add_le_add u v)
    rw [Nat.succ_mul (k+1),Nat.add_mul _ y (x^(k+1)),Nat.add_mul _ _ x,Nat.pow_succ x (k+1)]
    exact Nat.le_of_eq (by rw [Nat.pow_succ x k]; ac_rfl)

/-- An empty batch has probability at most 1/2 if its expected count is ≥ 1. -/
theorem half {x y k : Nat} (hk : 0<k) (large : x+y ≤ k*y) :
    2*x^k ≤ (x+y)^k := by
  cases k with
  | zero => omega
  | succ k =>
    apply Nat.le_trans _ (grow x y k)
    rw [Nat.two_mul]
    apply Nat.add_le_add_left
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)

theorem many_good {xs : List α} (P : β → α → Prop) (inputs : List β)
    {A Z d : Nat} (hz : 0<Z) (ratio : xs.length ≤ Z*A) (size : 2*inputs.length ≤ 2^d) :
    ∃ pool : List (Fin (Z*d) → α), pool ⊆ samples xs (Z*d) ∧
      xs.length^(Z*d) ≤ 2*pool.length ∧
      (∀ v ∈ pool, ∀ w ∈ inputs, A≤cnt xs (P w) → ∃ i, P w (v i)) ∧
      ∀ Q, cnt pool Q ≤ cnt (samples xs (Z*d)) Q := by
  let space := samples xs (Z*d)
  let bad (w : β) (v : Fin (Z*d) → α) := A ≤ cnt xs (P w) ∧ ∀ i, ¬P w (v i)
  let fail v := ∃ w ∈ inputs, bad w v
  let pool := space.filter (fun v => @decide (¬fail v) (Classical.propDecidable _))
  refine ⟨pool, fun _ hv => (List.mem_filter.mp hv).1, ?_, ?_, ?_⟩
  · have one (w : β) (_ : w ∈ inputs) : 2^d * cnt space (bad w) ≤ space.length := by
      by_cases ok : A ≤ cnt xs (P w)
      · have count : cnt space (bad w) ≤ cnt xs (fun x => ¬ P w x) ^ (Z*d) := by
          rw [← cnt_all]
          exact cnt_mono (fun _ _ h => h.2)
        have sum := cnt_neg xs (P w)
        have base := half (x := cnt xs (fun x => ¬P w x)) (y := cnt xs (P w)) hz
          (by rw [sum]; exact Nat.le_trans ratio (Nat.mul_le_mul_left _ ok))
        rw [sum] at base
        apply Nat.le_trans (Nat.mul_le_mul_left _ count)
        unfold space
        rw [length_samples,Nat.pow_mul,Nat.pow_mul xs.length,← Nat.mul_pow]
        exact Nat.pow_le_pow_left base _
      · simp [bad,ok,cnt_const]
    have all := cnt_union space inputs bad one
    have bound : 2*cnt space fail ≤ space.length := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n := d))
      rw [Nat.mul_left_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left 2 all)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ size
    have eq : pool.length + cnt space fail = space.length := cnt_neg space fail
    have len : space.length = xs.length^(Z*d) := length_samples _ _
    omega
  · intro v hv w hw ok
    have h : ¬fail v := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2
    exact Classical.byContradiction (fun no =>
      h ⟨w,hw,ok,fun i hi => no ⟨i,hi⟩⟩)
  · intro Q
    unfold pool cnt
    exact (List.Sublist.filter _ List.filter_sublist).length_le

/-- We can choose H buckets of ordered samples. Each large target is hit
    in every bucket. Each small target is hit in fewer than t buckets. -/
theorem sizedTables (xs : List α) (inputs : List β) (P : β → α → Prop)
    {A B d H G t : Nat} (pos : 0<xs.length) (ha : 0<A) (amax : A≤xs.length)
    (hd : 0<d) (size : 2*inputs.length ≤ 2^d)
    (rare : G*H*4*d*B ≤ A) (gap : inputs.length < G^t) :
    ∃ s : Nat, 0<s ∧ s=(xs.length/A+1)*d ∧ ∃ table : Fin H → Fin s → α,
      (∀ i j, table i j ∈ xs) ∧
      (∀ w ∈ inputs, A≤cnt xs (P w) → ∀ i, ∃ j, P w (table i j)) ∧
      ∀ w ∈ inputs, cnt xs (P w)≤B →
        successes table (fun v => ∃ j, P w (v j)) < t := by
  let Z := xs.length/A+1
  have hz : 0<Z := Nat.succ_pos _
  have ratio : xs.length ≤ Z*A := by
    unfold Z
    rw [Nat.succ_mul]
    have e := Nat.div_add_mod xs.length A
    rw [Nat.mul_comm A] at e
    have := Nat.mod_lt xs.length ha
    omega
  have upper : Z*A≤2*xs.length := by
    unfold Z
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self xs.length A
    omega
  obtain ⟨pool,sub,big,ok,smaller⟩ := many_good P inputs hz ratio size
  have pp : 0<pool.length := by
    have : 0<xs.length^(Z*d) := Nat.pow_pos pos
    omega
  let bad (w : β) (v : Fin (Z*d) → α) := ∃ j, P w (v j)
  have rate (w : β) (hw : cnt xs (P w) ≤ B) : G*(H*cnt pool (bad w)) ≤ pool.length := by
    have u : G*H*2*(Z*d)*B ≤ xs.length := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
      calc
        _ = Z*(G*H*4*d*B) := by rw [show 4=2*2 by decide]; ac_rfl
        _ ≤ Z*A := Nat.mul_le_mul_left _ rare
        _ ≤ 2*xs.length := upper
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    apply Nat.le_trans _ big
    have h := Nat.le_trans (smaller (bad w)) (cnt_any xs (P w) (Z*d))
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left G (Nat.mul_le_mul_left H h)))
    have e : xs.length^(Z*d)=xs.length*xs.length^(Z*d-1) := by
      have := Nat.mul_pos hz hd
      rw [← Nat.pow_succ',show (Z*d-1).succ=Z*d by omega]
    rw [e]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ u)
    apply Nat.le_trans _ (Nat.mul_le_mul_right (xs.length^(Z*d-1))
      (Nat.mul_le_mul_left (G*H*2*(Z*d)) hw))
    exact Nat.le_of_eq (by ac_rfl)
  let doomed (w : β) (f : Fin H → Fin (Z*d) → α) :=
    cnt xs (P w) ≤ B ∧ t≤successes f (bad w)
  have low (w : β) (_ : w ∈ inputs) : G^t*cnt (samples pool H) (doomed w) ≤ pool.length^H := by
    by_cases hw : cnt xs (P w)≤B
    · have h := tail pool (bad w) H t
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pp (n := t))
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.mul_le_mul_right (pool.length^t)
          (cnt_mono (P := doomed w) (fun _ _ z => z.2))) h))
      rw [Nat.mul_left_comm,← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rate w hw) _)
    · simp [doomed,hw,cnt_const]
  let fail f := ∃ w ∈ inputs, doomed w f
  have bound := cnt_union (samples pool H) inputs doomed low
  have existsTable : ∃ f ∈ samples pool H, ¬fail f := by
    apply Classical.byContradiction
    intro no
    have all : cnt (samples pool H) fail = (samples pool H).length :=
      List.length_filter_eq_length_iff.mpr (fun f hf =>
        @decide_eq_true (fail f) (Classical.propDecidable _) (Classical.byContradiction fun h => no ⟨f,hf,h⟩))
    rw [length_samples] at all
    change G^t * cnt (samples pool H) fail ≤ _ at bound
    rw [all] at bound
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos pp)) bound
  obtain ⟨f,hf,safe⟩ := existsTable
  have mem (i : Fin H) := mem_samples.mp hf i
  refine ⟨_,Nat.mul_pos hz hd,rfl,f,fun i j => mem_samples.mp (sub (mem i)) j,
    fun w hw size i => ok _ (mem i) w hw size,?_⟩
  exact fun w hw small => Nat.lt_of_not_ge fun h => safe ⟨w,hw,small,h⟩

theorem tables (xs : List α) (inputs : List β) (P : β → α → Prop)
    {A B d H G t : Nat} (pos : 0<xs.length) (ha : 0<A) (amax : A≤xs.length)
    (hd : 0<d) (size : 2*inputs.length ≤ 2^d)
    (rare : G*H*4*d*B ≤ A) (gap : inputs.length < G^t) :
    ∃ s : Nat, 0<s ∧ ∃ table : Fin H → Fin s → α,
      (∀ i j, table i j ∈ xs) ∧
      (∀ w ∈ inputs, A≤cnt xs (P w) → ∀ i, ∃ j, P w (table i j)) ∧
      ∀ w ∈ inputs, cnt xs (P w)≤B →
        successes table (fun v => ∃ j, P w (v j)) < t := by
  obtain ⟨s,p,_,h⟩ := sizedTables xs inputs P pos ha amax hd size rare gap
  exact ⟨s,p,h⟩

theorem map_nodup {xs : List α} {f : α → β} (nd : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x=f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest (fun y hy z hz => inj _ (by simp [hy]) _ (by simp [hz]))⟩
    intro h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    exact miss ((inj y (by simp [hy]) x (by simp) e) ▸ hy)

theorem samples_nodup {xs : List α} (nd : xs.Nodup) (n : Nat) :
    (samples xs n).Nodup := by
  induction n with
  | zero => simp [samples]
  | succ n ih =>
    rw [samples]
    generalize hy : samples xs n = ys at *
    clear hy
    induction xs with
    | nil => simp
    | cons x xs h =>
      obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨map_nodup ih ?_,h rest,?_⟩
      · intro v _ w _ e
        funext j
        exact congrFun e j.succ
      · intro v hv w hw eq
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
        obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp hw
        obtain ⟨u',_,rfl⟩ := List.mem_map.mp hy'
        have e : x=y := congrFun eq 0
        exact miss (e.symm ▸ hy)

theorem cnt_inject {xs : List α} {ys : List β} {P : α → Prop} {Q : β → Prop}
    (nd : xs.Nodup) (f : α → β) (inj : Function.Injective f)
    (feasible : ∀ x ∈ xs, P x → f x ∈ ys ∧ Q (f x)) : cnt xs P ≤ cnt ys Q := by
  let a := xs.filter (fun x => @decide (P x) (propDecidable _))
  let b := ys.filter (fun y => @decide (Q y) (propDecidable _))
  have sub : a.map f ⊆ b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hx
    obtain ⟨fm,fq⟩ := feasible x mem (of_decide_eq_true ok)
    exact List.mem_filter.mpr ⟨fm,decide_eq_true fq⟩
  have distinct : a.Nodup := nd.filter _
  have le := List.Nodup.length_le_of_subset
    (map_nodup distinct (f := f) (fun _ _ _ _ e => inj e)) sub
  rw [List.length_map] at le
  exact le

theorem cnt_nonzero {xs : List α} {P : α → Prop} {x : α}
    (mem : x ∈ xs) (ok : P x) : 0<cnt xs P :=
  List.length_pos_of_mem (List.mem_filter.mpr
    ⟨mem,@decide_eq_true _ (propDecidable _) ok⟩)

theorem cnt_congr (xs : List α) {P Q : α → Prop}
    (eq : ∀ x ∈ xs, P x ↔ Q x) : cnt xs P=cnt xs Q :=
  Nat.le_antisymm (cnt_mono fun x h => (eq x h).mp) (cnt_mono fun x h => (eq x h).mpr)

theorem cnt_pieces {xs : List α} {P Q R : α → Prop}
    (split : ∀ x, R x ↔ P x ∨ Q x) (disjoint : ∀ x, P x → Q x → False) :
    cnt xs R=cnt xs P+cnt xs Q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cnt_cons,cnt_cons,cnt_cons,ih]
    by_cases p : P x
    · have q : ¬ Q x := disjoint x p
      simp [split,p,q]; omega
    · by_cases q : Q x <;> simp [split,p,q] <;> omega

end PathWeaverFormal.FiniteTables
