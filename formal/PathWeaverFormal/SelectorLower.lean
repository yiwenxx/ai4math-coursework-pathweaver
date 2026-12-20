import PathWeaverFormal.GridSelection

/-!
An advice bound for nested, variable-rank comparisons only.  Look at the
bottom Boolean subgrid, guess the lower input's query list and expose it.
Repeatedly complete the unexposed entries by ones. The upper input's list
must discover a new zero, ruling out at least one of 2^L branches each time.
-/
namespace PathWeaverFormal.SelectorLower
open Classical FiniteTables BlockSelector

variable {α β : Type} {m L J r t : Nat}

private theorem fibres (xs : List α) (f : α → β) (P Q : α → Prop)
    (a b : Nat) (ys : List β) (nd : ys.Nodup)
    (hyp : ∀ x, P x → a*cnt xs (fun z => P z ∧ f z=f x) ≤
      b*cnt xs (fun z => Q z ∧ f z=f x)) :
    a*cnt xs (fun x => P x ∧ f x ∈ ys) ≤ b*cnt xs (fun x => Q x ∧ f x ∈ ys) := by
  induction ys with
  | nil => simp only [List.not_mem_nil,and_false,cnt_const,ite_false,Nat.mul_zero,Nat.le_refl]
  | cons u ys ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    have step (R : α → Prop) :
        cnt xs (fun x => R x ∧ f x ∈ u::ys) =
        cnt xs (fun x => R x ∧ f x=u) + cnt xs (fun x => R x ∧ f x ∈ ys) := by
      apply cnt_pieces
      · intro x
        simp only [List.mem_cons]
        grind
      · grind
    rw [step P,step Q,Nat.mul_add,Nat.mul_add b]
    apply Nat.add_le_add _ (ih nd')
    by_cases hit : ∃ x, P x ∧ f x=u
    · obtain ⟨x,p,rfl⟩ := hit
      exact hyp x p
    · have z : cnt xs (fun x => P x ∧ f x=u)=0 := by
        rw [cnt_congr xs (Q := fun _ => False) (fun x _ => by grind),cnt_const]
        simp
      simp [z]

private abbrev Row (m : Nat) := Fin m → Bool
private def cube (m : Nat) := samples [false,true] m
private theorem all_rows (x : Row m) : x ∈ cube m := by
  apply mem_samples.mpr
  intro i
  cases x i <;> simp
private theorem distinct (m : Nat) : (cube m).Nodup := samples_nodup (by decide) m
private theorem rows (m : Nat) : (cube m).length=2^m := by simp [cube,length_samples]

private def obs (ids : Fin L → Fin m) (x : Row m) (j : Fin L) := x (ids j)
private def seen (ids : Fin L → Fin m) := (List.finRange L).map ids
private theorem observed (ids : Fin L → Fin m) (j : Fin L) : ids j ∈ seen ids :=
  List.mem_map.mpr ⟨j,by simp,rfl⟩

private def face (is : List (Fin m)) (x y : Row m) := ∀ i ∈ is, y i=x i

private theorem face_cut (is : List (Fin m)) (ids : Fin L → Fin m) (w x y : Row m)
    (ok : face is w x) :
    (face is w y ∧ obs ids y=obs ids x) ↔ face (seen ids++is) x y := by
  constructor
  · rintro ⟨h,e⟩ i mem
    rcases List.mem_append.mp mem with l|r
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp l
      exact congrFun e j
    · exact (h i r).trans (ok i r).symm
  · intro h
    constructor
    · exact fun i hi => (h i (List.mem_append_right _ hi)).trans (ok i hi)
    · exact funext fun j => h (ids j) (List.mem_append_left _ (observed ids j))

private theorem probe (ids : Fin L → Fin m) (P Q : Row m → Prop) (a b : Nat)
    (hyp : ∀ x, P x →
      a*cnt (cube m) (fun z => P z ∧ obs ids z=obs ids x) ≤
      b*cnt (cube m) (fun z => Q z ∧ obs ids z=obs ids x)) :
    a*cnt (cube m) P ≤ b*cnt (cube m) Q := by
  have h := fibres (cube m) (obs ids) P Q a b (cube L) (distinct _) hyp
  simpa only [all_rows,and_true] using h

/-- Replacing at most L bits by their prescribed values costs at most 2^L. -/
private theorem branch (is : List (Fin m)) (ids : Fin L → Fin m) (w y : Row m)
    (hy : face is w y) :
    cnt (cube m) (face is w) ≤
      2^L*cnt (cube m) (fun x => face is w x ∧ obs ids x=obs ids y) := by
  let R (x : Row m) := face is w x ∧ obs ids x=obs ids y
  let P (v : Row L) (x : Row m) := face is w x ∧ obs ids x=v
  have each (v : Row L) (_ : v ∈ cube L) : 1*cnt (cube m) (P v) ≤ cnt (cube m) R := by
    rw [Nat.one_mul]
    by_cases yes : ∃ x, P v x
    · obtain ⟨u,hu⟩ := yes
      let flip (x : Row m) (i : Fin m) := if u i=y i then x i else !(x i)
      apply cnt_inject (distinct m) flip
      · intro x z h
        funext i
        have e := congrFun h i
        unfold flip at e
        split at e <;> simpa using e
      · intro x _ h
        have eq (i) (hi : x i=u i) : flip x i=y i := by
          simp only [flip,hi]
          cases u i <;> cases y i <;> decide
        refine ⟨all_rows _,?_,?_⟩
        · intro i hi
          exact (eq i ((h.1 i hi).trans (hu.1 i hi).symm)).trans (hy i hi)
        · exact funext fun j => eq _ (congrFun (h.2.trans hu.2.symm) j)
    · rw [cnt_congr (cube m) (Q := fun _ => False) (fun x _ => by grind),cnt_const]
      simp
  have cover : cnt (cube m) (face is w) =
      cnt (cube m) (fun x => ∃ v ∈ cube L, P v x) :=
    cnt_congr _ fun x _ => ⟨fun h => ⟨obs ids x,all_rows _,h,rfl⟩,
      fun ⟨_,_,h,_⟩ => h⟩
  rw [cover,← Nat.one_mul (cnt _ _),← rows]
  exact cnt_union _ _ P each

private noncomputable def weight (x : Row m) :=
  cnt (List.finRange m) (fun i => x i=true)

private theorem bottom_half (m : Nat) :
    (cube m).length ≤ 2*cnt (cube m) (fun x => 2*weight x≤m) := by
  let P (x : Row m) := 2*weight x≤m
  have e := cnt_neg (cube m) P
  have le : cnt (cube m) (fun x => ¬P x) ≤ cnt (cube m) P := by
    apply cnt_inject (distinct m) (fun x i => !(x i))
    · intro x y h
      exact funext fun i => by simpa using congrFun h i
    · intro x _ hx
      refine ⟨all_rows _,?_⟩
      have a : weight (fun i => !(x i)) + weight x=m := by
        unfold weight
        rw [cnt_congr (List.finRange m) (Q := fun i => ¬x i=true)
          (fun i _ => by simp),cnt_neg,List.length_finRange]
      unfold P at *
      omega
  change (cube m).length ≤ 2*cnt (cube m) P
  omega

theorem count_of_covered {S : Fin m → Prop} (h : Covered S r) :
    cnt (List.finRange m) S ≤ r := by
  obtain ⟨id,sub⟩ := h
  have inc : (List.finRange m).filter (fun i => @decide (S i) (propDecidable _)) ⊆
      (List.finRange r).map id := by
    intro i hi
    obtain ⟨j,hj⟩ := sub i (of_decide_eq_true (List.mem_filter.mp hi).2)
    exact List.mem_map.mpr ⟨j,by simp,hj⟩
  have le := List.Nodup.length_le_of_subset ((List.nodup_finRange m).filter _) inc
  simpa [cnt] using le

private def grid (p : 2≤J) (x : Row m) (i : Fin m) : Fin J :=
  ⟨(x i).toNat,by cases x i <;> simp <;> omega⟩

private theorem gap (p : 2≤J) (T : (Fin m → Fin J) → Fin L → Fin m)
    (sel : Selects T r) (is : List (Fin m)) (w : Row m)
    (short : 2*(is.length+r)<m) :
    ∃ y : Row m, face is w y ∧ ∀ x : Row m, face is w x → 2*weight x≤m →
      (∀ j, T (grid p x) j ∈ is) → obs (T (grid p y)) x ≠ obs (T (grid p y)) y := by
  let y : Row m := fun i => if i ∈ is then w i else true
  have agree : face is w y := fun i h => by simp [y,h]
  refine ⟨y,agree,?_⟩
  intro x ok low inside equal
  have e (i : Fin m) (hi : i ∈ is) : x i=y i := (ok i hi).trans (agree i hi).symm
  have same (i : Fin m) (hi : x i=y i) : grid p x i=grid p y i := by simp [grid,hi]
  have ord (i) : (grid p x i).val ≤ (grid p y i).val := by
    by_cases h : i ∈ is
    · rw [same i (e i h)]; exact Nat.le_refl _
    · simp [grid,y,h]
      cases x i <;> decide
  have cov := sel _ _ ord (fun j => same _ (e _ (inside j))) (fun j => same _ (congrFun equal j))
  let I := List.finRange m
  have total : m ≤ weight x + (cnt I (fun i => i ∈ is)+
      cnt I (fun i => grid p x i ≠ grid p y i)) := by
    have sub : cnt I (fun _ => True) ≤ cnt I (fun i => x i=true ∨
        (i ∈ is ∨ grid p x i ≠ grid p y i)) := by
      apply cnt_mono
      intro i _ _
      by_cases b : i ∈ is
      · exact Or.inr (Or.inl b)
      · cases h : x i
        · exact Or.inr (Or.inr (by simp [grid,y,h,b,Fin.ext_iff]))
        · exact Or.inl rfl
    rw [cnt_const,ite_eq_left trivial,show I.length=m from List.length_finRange] at sub
    exact Nat.le_trans sub (Nat.le_trans (cnt_or _ _ _) (Nat.add_le_add (Nat.le_refl _) (cnt_or _ _ _)))
  have sz : cnt I (fun i => i ∈ is) ≤ is.length := by
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange m).filter _)
    intro i hi
    exact @of_decide_eq_true (i ∈ is) (propDecidable _) (List.mem_filter.mp hi).2
  have cv : cnt I (fun i => grid p x i ≠ grid p y i) ≤ r := count_of_covered cov
  omega

private def portion (T : (Fin m → Fin J) → Fin L → Fin m) (p : 2≤J)
    (v : Fin L → Fin m) (x : Row m) := T (grid p x)=v ∧ 2*weight x≤m

private theorem restrict_count (p : 2≤J) (T : (Fin m → Fin J) → Fin L → Fin m)
    (sel : Selects T r) (v : Fin L → Fin m) (t : Nat)
    (is : List (Fin m)) (w : Row m) (has : ∀ j, v j ∈ is)
    (room : 2*(is.length+t*L+r)<m) :
    (2^L)^t*cnt (cube m) (fun x => portion T p v x ∧ face is w x) ≤
      (2^L-1)^t*cnt (cube m) (face is w) := by
  induction t generalizing is w with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact cnt_mono fun _ _ h => h.2
  | succ t ih =>
    rw [Nat.succ_mul t L] at room
    obtain ⟨y,hy,miss⟩ := gap p T sel is w (by omega)
    let ids := T (grid p y)
    let P (x : Row m) := portion T p v x ∧ face is w x
    let Q (x : Row m) := face is w x ∧ obs ids x ≠ obs ids y
    have reject (x) (hx : P x) : obs ids x ≠ obs ids y :=
      miss x hx.2 hx.1.2 (by rw [hx.1.1];exact has)
    have one : (2^L)^t*cnt (cube m) P ≤ (2^L-1)^t*cnt (cube m) Q := by
      apply probe ids
      intro x hx
      have a : cnt (cube m) (fun z => P z ∧ obs ids z=obs ids x) =
          cnt (cube m) (fun z => portion T p v z ∧ face (seen ids++is) x z) := by
        apply cnt_congr
        intro z _
        exact and_assoc.trans (and_congr_right fun _ => face_cut _ _ _ _ _ hx.2)
      have b : cnt (cube m) (fun z => Q z ∧ obs ids z=obs ids x) =
          cnt (cube m) (face (seen ids++is) x) := by
        apply cnt_congr
        intro z _
        rw [← face_cut _ _ w _ _ hx.2]
        unfold Q
        have := reject x hx
        grind
      rw [a,b]
      apply ih _ _ (fun j => List.mem_append_right _ (has j))
      simp only [List.length_append,seen,List.length_map,List.length_finRange]
      omega
    have two : 2^L*cnt (cube m) Q ≤ (2^L-1)*cnt (cube m) (face is w) := by
      have all : cnt (cube m) (face is w) = cnt (cube m) Q+
          cnt (cube m) (fun x => face is w x ∧ obs ids x=obs ids y) := by
        unfold Q
        apply cnt_pieces <;> grind
      have h := branch is ids w y hy
      have sc := congrArg (2^L * ·) all
      rw [Nat.mul_add] at sc
      have a : 1≤2^L := Nat.two_pow_pos _
      have b := congrArg (· * cnt (cube m) (face is w)) (Nat.sub_add_cancel a)
      rw [Nat.add_mul,Nat.one_mul] at b
      omega
    calc
      _ = 2^L*((2^L)^t*cnt (cube m) P) := by rw [Nat.pow_succ',Nat.mul_assoc]
      _ ≤ 2^L*((2^L-1)^t*cnt (cube m) Q) := Nat.mul_le_mul_left _ one
      _ = (2^L-1)^t*(2^L*cnt (cube m) Q) := Nat.mul_left_comm _ _ _
      _ ≤ _ := by rw [Nat.pow_succ (2^L-1),Nat.mul_assoc]; exact Nat.mul_le_mul_left _ two

/-- Each factor 2 in the advice count buys at most 2^L rounds of L probes. -/
theorem budget {d : Nat} (p : 2≤J) (T : (Fin m → Fin J) → Fin L → Fin m)
    (sel : Selects T r) (cap : 2*m^L<2^d) :
    m ≤ 2*(L+d*2^L*L+r) := by
  apply Nat.le_of_not_gt
  intro room
  let t := d*2^L
  let V := samples (List.finRange m) L
  have estimate (v : Fin L → Fin m) (_ : v ∈ V) :
      (2^L)^t*cnt (cube m) (portion T p v) ≤ (2^L-1)^t*(cube m).length := by
    have eq : cnt (cube m) (fun _ => True)=(cube m).length := by simp [cnt_const]
    rw [← eq]
    apply probe v
    intro x _
    have h (z : Row m) : obs v z=obs v x ↔ face (seen v) x z := by
      constructor
      · intro e i hi
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        exact congrFun e j
      · exact fun a => funext fun j => a _ (observed v j)
    simp only [h,true_and]
    exact restrict_count p T sel v t _ x (observed v) (by
      simpa [seen,t] using room)
  have union := cnt_union (cube m) V (portion T p) estimate
  have small : cnt (cube m) (fun x => 2*weight x≤m) ≤
      cnt (cube m) (fun x => ∃ v ∈ V, portion T p v x) := by
    apply cnt_mono
    exact fun x _ h => ⟨T (grid p x),mem_samples.mpr (by simp),rfl,h⟩
  have le := Nat.le_trans (Nat.mul_le_mul_left _ small) union
  rw [show V.length=m^L by simp [V,length_samples]] at le
  have lower := Nat.mul_le_mul_left ((2^L)^t) (bottom_half m)
  rw [Nat.mul_left_comm _ 2 _] at lower
  have up := Nat.le_trans lower (Nat.mul_le_mul_left 2 le)
  rw [← Nat.mul_assoc (m^L),← Nat.mul_assoc 2,← Nat.mul_assoc 2] at up
  have pos : 0<(cube m).length := by rw [rows]; exact Nat.two_pow_pos _
  have bound := Nat.le_of_mul_le_mul_right up pos
  have hl : 0<L := by
    by_cases h : L=0
    · have posd : d≠0 := by intro eq; simp [h,eq] at cap
      simp [t,h,Nat.zero_pow (Nat.pos_of_ne_zero posd)] at bound
    · omega
  have pow : 1≤2^L := Nat.two_pow_pos _
  have cut := half (x := 2^L-1) (y := 1) (k := 2^L) pow (by omega)
  rw [Nat.sub_add_cancel pow] at cut
  have gain := Nat.pow_le_pow_left cut d
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (2^L) d] at gain
  have b : 0<2^L-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1<2) hl
    rw [Nat.pow_zero] at this
    omega
  exact Nat.not_lt_of_ge (Nat.le_trans gain bound) (Nat.mul_lt_mul_of_pos_right cap (Nat.pow_pos b))

private theorem room_lemma {j : Nat} (big : 8*(L+1)≤j) :
    4*(L+(2+L*(j+1))*2^L*L)<2^j := by
  have slack : 2^(2+3*L)*(j+4)<2^j := by
    obtain ⟨u,rfl⟩ := Nat.le.dest big
    clear big
    induction u with
    | zero =>
      rw [Nat.add_zero]
      have a : 8*(L+1)+4 ≤ 2^(4+L) := by
        rw [Nat.pow_add]
        have b : L+1≤2^L := Nat.lt_two_pow_self
        omega
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a)
      rw [← Nat.pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    | succ u ih =>
      rw [← Nat.add_assoc (8*(L+1)) u 1,Nat.pow_succ]
      apply Nat.lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2))
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  have small : L+1≤2^L := Nat.lt_two_pow_self
  have first : 4*(L+(2+L*(j+1))*2^L*L) ≤ 4*((L+1)*(L+1)*2^L)*(j+4) := by
    have e := Nat.mul_le_mul_left L (Nat.le_trans (Nat.succ_pos L) small)
    grind only
  apply Nat.lt_of_le_of_lt first
  apply Nat.lt_of_le_of_lt _ slack
  apply Nat.mul_le_mul_right
  rw [show 2+3*L=2+(L+L+L) by omega,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul small small))

/-- Even nested inputs with a gap exceeding a quarter of the coordinates
    require logarithmically many probes. No lower bound on arbitrary h(N)
    colourings is implicit in this statement. -/
theorem logarithmic (p : 2≤J) (T : (Fin m → Fin J) → Fin L → Fin m)
    (sel : Selects T r) (gap : 4*r≤m) : m < 2^(8*(L+1)) := by
  apply Nat.lt_of_not_ge
  intro h
  have big : 8*(L+1)≤m.log2 := by
    by_cases e : m.log2+1≤8*(L+1)
    · exact False.elim (Nat.not_le_of_lt (Nat.lt_log2_self (n := m))
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) e) h))
    · omega
  have cap : 2*m^L<2^(2+L*(m.log2+1)) := by
    rw [Nat.pow_add,Nat.mul_comm L, Nat.pow_mul]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide : 2<2^2)
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) L)
      (Nat.pow_pos (Nat.two_pow_pos _))
  have le := budget p T sel cap
  have small := Nat.lt_of_lt_of_le (room_lemma big) (Nat.log2_self_le
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)))
  omega

#print axioms budget
#print axioms logarithmic
end PathWeaverFormal.SelectorLower
