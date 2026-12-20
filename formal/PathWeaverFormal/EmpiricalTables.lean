import PathWeaverFormal.EmpiricalTails

/-!
Double counting the two kinds of empirical error on a common sample.
In particular, the false positive estimate includes *all* positive
scores, even when their denominators are very large.
-/
namespace PathWeaverFormal.Empirical
open Classical FiniteTables Shell ProjectionTails
variable {α β : Type} {m t j u : Nat}

theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0=total ys (fun _ => 0);simp [total_const]
  | cons x xs ih =>
    rw [total_cons,ih]
    simp only [total_cons,total_add]

theorem indicator (xs : List α) (P : α → Prop) :
    cnt xs P=total xs (fun x => if P x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cnt_cons,total_cons,ih,Nat.add_comm]

theorem count_swap (xs : List α) (ys : List β) (P : α → β → Prop) :
    total xs (fun x => cnt ys (P x)) = total ys (fun y => cnt xs (fun x => P x y)) := by
  simp only [indicator]
  exact sum_swap _ _ _

theorem scale_count (xs : List α) (ys : List β)
    (P : α → Prop) (Q : α → β → Prop) (a b : Nat)
    (bound : ∀ x, P x → a*cnt ys (Q x)≤b) :
    a*total ys (fun y => cnt xs (fun x => P x ∧ Q x y)) ≤ cnt xs P*b := by
  induction xs with
  | nil => change a*total ys (fun _ => 0) ≤ 0*b;simp [total_const]
  | cons x xs ih =>
    rw [cnt_cons,Nat.add_mul]
    simp only [cnt_cons,total_add,Nat.mul_add]
    apply Nat.add_le_add ih
    by_cases h : P x
    · have he := bound x h
      rw [indicator] at he
      simpa [h] using he
    · simp [h,total_const]

theorem sum_on (xs : List α) (f g : α → Nat)
    (le : ∀ x ∈ xs, f x≤g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (le _ (by simp)) (ih (by intro i hi;exact le _ (by simp [hi])))

theorem sum_fails (ys : List β) (P : β → Prop) (n : Nat) :
    ys.length*total (samples ys n) (fun v => successes v P)=
      (samples ys n).length*(n*cnt ys P) := by
  induction n with
  | zero => simp [successes,total,cnt,samples]
  | succ n ih =>
    have rect' (ls : List β) (vs : List (Fin n → β)) :
        total (ls.flatMap fun a => vs.map (fun v => Fin.cases a v))
          (fun v => successes v P) =
            ls.length*total vs (fun v => successes v P)+vs.length*cnt ls P := by
      induction ls with
      | nil => simp [total,cnt]
      | cons a ls ind =>
        have app {α : Type} (l r : List α) (f : α → Nat) :
            total (l++r) f=total l f+total r f := by simp [total]
        rw [List.flatMap_cons,app,ind,List.length_cons,cnt_cons]
        have cons (v : Fin n → β) :
            successes (Fin.cases a v) P = successes v P+(if P a then 1 else 0) := by
          by_cases b : P a <;> simp [successes,List.finRange_succ,cnt_cons,cnt_map,b]
        have eq :
            total (vs.map (fun v => Fin.cases a v)) (fun v => successes v P)=
            total vs (fun v => successes v P)+vs.length*(if P a then 1 else 0) := by
          have mp {α β : Type} (w : List α) (f : α → β) (g : β → Nat) :
              total (w.map f) g=total w (fun i => g (f i)) := by simp [total,Function.comp_def]
          rw [mp]
          simp only [cons,total_add,total_const]
        rw [eq,Nat.succ_mul,Nat.mul_add]
        omega
    rw [length_samples,Nat.pow_succ',samples,rect',Nat.succ_mul,Nat.mul_add ys.length,Nat.mul_add]
    rw [length_samples] at ih
    rw [length_samples]
    grind only

def Layers (xs rs : List α) (ys : List β) (P : α → β → Prop) (u : Nat) :=
  ∀ j : Nat, 0<j →
    cnt rs (fun x => ys.length≤2^j*cnt ys (P x)) ≤ 2^(j*u)*xs.length

theorem missedAt (r : Nat) (xs : List α) (ys : List β) (P : α → β → Prop)
    (pos : 0<ys.length) (hu : 0<u)
    (hit : 2^(31+2*r) * total xs (fun x => cnt ys (fun y => ¬P x y)) ≤ xs.length*ys.length) :
    (4096*2^r) * total (samples ys (trialsAt r u))
      (fun v => cnt xs (fun x => ¬acceptedAt r (P x) v)) ≤
      xs.length*(samples ys (trialsAt r u)).length := by
  let n := trialsAt r u
  let vs := samples ys n
  let fails (x : α) (v : Fin n → β) := successes v (fun y => ¬P x y)
  let miss (x : α) (v : Fin n → β) := ¬acceptedAt r (P x) v
  have one : (allowance u*ys.length) * total xs (fun x => cnt vs (miss x)) ≤
      (vs.length*n) * total xs (fun x => cnt ys (fun y => ¬P x y)) := by
    rw [← total_mul,← total_mul]
    apply total_mono
    intro x
    have a := markov vs (miss x) (fails x) (B := allowance u)
      (by intro v h;unfold miss acceptedAt at h;exact Nat.le_of_not_ge h)
    rw [Nat.mul_comm (allowance u),Nat.mul_assoc,Nat.mul_assoc vs.length]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_of_eq (sum_fails ys _ n))
  have two := Nat.mul_le_mul_left (vs.length*n) hit
  rw [Nat.mul_left_comm] at two
  have e := Nat.le_trans (Nat.mul_le_mul_left (2^(31+2*r)) one) two
  have a : 0<allowance u*ys.length := Nat.mul_pos (Nat.mul_pos (by decide) hu) pos
  change (4096*2^r) * total vs (fun v => cnt xs (fun x => miss x v)) ≤ xs.length*vs.length
  rw [← count_swap xs vs miss]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0<4096) (Nat.two_pow_pos r)) a)
  let F := total xs (fun x => cnt vs (miss x))
  calc
    _ = ((4096*2^r)*(4096*2^r))*(allowance u*ys.length*F) := by unfold F;ac_rfl
    _ ≤ 2^(31+2*r)*(allowance u*ys.length*F) := Nat.mul_le_mul_right _ (by
      rw [Nat.pow_add,Nat.two_mul,Nat.pow_add,show 4096*2^r*(4096*2^r)=4096*4096*(2^r*2^r) by ac_rfl]
      exact Nat.mul_le_mul_right _ (by decide))
    _ ≤ vs.length*n*(xs.length*ys.length) := e
    _ = _ := by change vs.length*((4096*2^r)*allowance u)*(xs.length*ys.length) =
                    (4096*2^r)*(allowance u*ys.length)*(xs.length*vs.length)
                ac_rfl

def BadAt (r : Nat) (ys : List β) (P : α → β → Prop) (x : α) :=
  ys.length ≤ (1024*2^r)*cnt ys (fun y => ¬P x y)

theorem false_posAt (r : Nat) (hr : r≤u) (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (pos : 0<ys.length) (hu : 0<u) (levels : Layers xs rs ys P u) :
    (4096*2^r) * total (samples ys (trialsAt r u))
      (fun v => cnt rs (fun x => BadAt r ys P x ∧ acceptedAt r (P x) v)) ≤
      xs.length*(samples ys (trialsAt r u)).length := by
  let vs := samples ys (trialsAt r u)
  let V := xs.length*vs.length
  let Q (j : Nat) (x : α) := BadAt r ys P x ∧ ys.length≤2^j*cnt ys (P x)
  let N (A : α → Prop) := total vs (fun v => cnt rs (fun x => A x ∧ acceptedAt r (P x) v))
  have cutoff (j : Nat) : 2^(j+12+r)*N (Q j) + V ≤ 2^j*V := by
    induction j with
    | zero =>
      have no (x : α) : ¬Q 0 x := by
        have := cnt_neg ys (P x)
        simp only [Q,BadAt,Nat.pow_zero,Nat.one_mul]
        intro h
        have e : cnt ys (fun y => ¬P x y)=0 := by omega
        rw [e,Nat.mul_zero] at h
        omega
      simp [N,no,cnt_const,total_const]
    | succ j ih =>
      let new (x : α) := Q (j+1) x ∧ ¬Q j x
      have tail := scale_count rs vs new (fun x => acceptedAt r (P x)) (2^((j+1)*(u+14+r)))
        vs.length (by
          intro x h
          have a := h.1.1
          apply rareAt hr hu _ _ (Nat.succ_pos j) a
          exact Nat.le_of_not_ge (fun h' => h.2 ⟨a,h'⟩))
      have num : cnt rs new ≤ 2^((j+1)*u)*xs.length :=
        Nat.le_trans (cnt_mono (fun _ _ h => h.1.2)) (levels _ (Nat.succ_pos j))
      have bound : 2^(j+1+12+r)*N new ≤ V := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos ((j+1)*u))
        rw [← Nat.mul_assoc,← Nat.pow_add]
        apply Nat.le_trans _ (Nat.le_trans (Nat.le_trans tail (Nat.mul_le_mul_right _ num))
          (Nat.le_of_eq (Nat.mul_assoc _ _ _)))
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (by rw [Nat.mul_add,Nat.mul_add,Nat.succ_mul _ r]; omega))
      have split : N (Q (j+1)) ≤ N (Q j)+N new := by
        unfold N
        rw [← total_add]
        apply total_mono
        intro v
        apply Nat.le_trans _ (cnt_or _ _ _)
        apply cnt_mono
        intro x _ h
        by_cases t : Q j x
        · exact Or.inl ⟨t,h.2⟩
        · exact Or.inr ⟨⟨h.1,t⟩,h.2⟩
      have e := Nat.mul_le_mul_left (2^(j+1+12+r)) split
      rw [Nat.mul_add,show j+1+12+r=j+12+r+1 by omega,Nat.pow_succ',
          Nat.mul_assoc,Nat.mul_assoc 2 (2^(j+12+r)) (N (Q j)),
          Nat.mul_assoc 2 (2^(j+12+r)) (N new)] at e
      rw [show j+1+12+r=j+12+r+1 by omega,Nat.pow_succ',Nat.mul_assoc] at bound
      rw [show j+1+12+r=j+12+r+1 by omega,Nat.pow_succ',Nat.mul_assoc,show 2^(j+1)=2*2^j from Nat.pow_succ',
          Nat.mul_assoc 2 (2^j)]
      omega
  have all : N (BadAt r ys P) ≤ N (Q ys.length) := by
    apply sum_on
    intro v hv
    apply cnt_mono
    intro x _ h
    refine ⟨⟨h.1,?_⟩,h.2⟩
    have a : 0<cnt ys (P x) := by
      apply Classical.byContradiction
      intro zero
      have bad : ∀ i, ¬P x (v i) :=
        fun i h' => zero (cnt_nonzero (mem_samples.mp hv i) h')
      have b := h.2
      have eq := cnt_congr (List.finRange (trialsAt r u))
        (P := fun i => ¬P x (v i)) (Q := fun _ => True)
        (fun i _ => iff_true_intro (bad i))
      unfold acceptedAt successes at b
      rw [eq,cnt_const,ite_true,List.length_finRange] at b
      have lo : 4096*allowance u ≤ trialsAt r u := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      unfold allowance at b lo
      omega
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ a)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos ys.length)
  rw [show 4096*2^r=2^(12+r) by rw [Nat.pow_add]]
  change 2^ys.length*(2^(12+r)*N (BadAt r ys P)) ≤ 2^ys.length*V
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.add_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ all)
    (Nat.le_trans (Nat.le_add_right _ _) (cutoff _))

def GoodAt (r : Nat) (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (v : Fin (trialsAt r u) → β) :=
  (1024*2^r)*cnt xs (fun x => ¬acceptedAt r (P x) v) ≤ xs.length ∧
  (1024*2^r)*cnt rs (fun x => BadAt r ys P x ∧ acceptedAt r (P x) v) ≤ xs.length

theorem manyAt (r : Nat) (hr : r≤u) (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (px : 0<xs.length) (pos : 0<ys.length) (hu : 0<u)
    (levels : Layers xs rs ys P u)
    (hit : 2^(31+2*r) * total xs (fun x => cnt ys (fun y => ¬P x y)) ≤ xs.length*ys.length) :
    (samples ys (trialsAt r u)).length ≤
      2*cnt (samples ys (trialsAt r u)) (GoodAt r (u := u) xs rs ys P) := by
  let vs := samples ys (trialsAt r u)
  let left := fun v : Fin (trialsAt r u) → β => cnt xs (fun x => ¬acceptedAt r (P x) v)
  let right := fun v : Fin (trialsAt r u) → β =>
    cnt rs (fun x => BadAt r ys P x ∧ acceptedAt r (P x) v)
  let ok := GoodAt r (u := u) xs rs ys P
  have cost := markov vs (fun v => ¬ok v) (fun v => (1024*2^r)*(left v+right v))
    (B := xs.length) (by
      intro v h
      change ¬((1024*2^r)*left v ≤ xs.length ∧ (1024*2^r)*right v ≤ xs.length) at h
      rw [Nat.mul_add]
      omega)
  rw [total_mul,total_add,Nat.mul_add] at cost
  simp only [Nat.mul_assoc] at cost
  have le : (4096*2^r)*total vs left ≤ xs.length*vs.length := missedAt r _ _ P pos hu hit
  have re : (4096*2^r)*total vs right ≤ xs.length*vs.length := false_posAt r hr _ _ _ P pos hu levels
  have eq := congrArg (xs.length*·) (cnt_neg vs ok)
  simp only [Nat.mul_assoc] at le re
  rw [Nat.mul_add] at eq
  change vs.length≤2*cnt vs ok
  apply Nat.le_of_mul_le_mul_left _ px
  rw [Nat.mul_left_comm]
  omega

theorem missed (xs : List α) (ys : List β) (P : α → β → Prop)
    (pos : 0<ys.length) (hu : 0<u)
    (hit : 2^31 * total xs (fun x => cnt ys (fun y => ¬P x y)) ≤ xs.length*ys.length) :
    4096 * total (samples ys (observations u))
      (fun v => cnt xs (fun x => ¬accepted (P x) v)) ≤
      xs.length*(samples ys (observations u)).length := by
  exact missedAt 0 xs ys P pos hu hit

def Bad (ys : List β) (P : α → β → Prop) (x : α) :=
  ys.length ≤ 1024*cnt ys (fun y => ¬P x y)

theorem false_pos (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (pos : 0<ys.length) (hu : 0<u) (levels : Layers xs rs ys P u) :
    4096 * total (samples ys (observations u))
      (fun v => cnt rs (fun x => Bad ys P x ∧ accepted (P x) v)) ≤
      xs.length*(samples ys (observations u)).length := by
  exact false_posAt 0 (Nat.zero_le _) xs rs ys P pos hu levels

def Good (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (v : Fin (observations u) → β) :=
  1024*cnt xs (fun x => ¬accepted (P x) v) ≤ xs.length ∧
  1024*cnt rs (fun x => Bad ys P x ∧ accepted (P x) v) ≤ xs.length

theorem many (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (px : 0<xs.length) (pos : 0<ys.length) (hu : 0<u)
    (levels : Layers xs rs ys P u)
    (hit : 2^31 * total xs (fun x => cnt ys (fun y => ¬P x y)) ≤ xs.length*ys.length) :
    (samples ys (observations u)).length ≤
      2*cnt (samples ys (observations u)) (Good (u := u) xs rs ys P) := by
  exact manyAt 0 (Nat.zero_le _) xs rs ys P px pos hu levels hit

#print axioms many
end PathWeaverFormal.Empirical
