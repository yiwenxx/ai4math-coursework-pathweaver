import PathWeaverFormal.Ranked.Avoid

/-!
A small restriction of a dense family on a Boolean cube. After fixing
a short list of coordinates, every short consistent pattern retains
a substantial fraction of the restricted family.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

def agrees (C : List (Fin n)) (x y : Row n) := ∀ a∈C, x a=y a

def readAt (w : List (Fin n)) (x : Row n) : Row w.length := fun j => x (w.get j)

theorem agree_read {w : List (Fin n)} {x y : Row n} :
    agrees w x y ↔ readAt w x=readAt w y := by
  constructor
  · intro h
    exact funext (fun j => h (w.get j) (List.get_mem ..))
  · intro h a ha
    obtain ⟨j,rfl⟩ := List.get_of_mem ha
    exact congrFun h j

theorem cnt_yes (xs : List α) {P : α → Prop} (h : ∀ a∈xs, P a) :
    cnt xs P=xs.length := by
  rw [cnt_congr _ (Q:=fun _ => True) (fun x hx => iff_true_intro (h x hx)),cnt_const,ite_true]

theorem one_of_pos {xs : List α} {P : α → Prop} (h : 0<cnt xs P) : ∃ x∈xs, P x := by
  apply Classical.byContradiction
  intro no
  rw [cnt_congr _ (Q:=fun _ => False) (by grind),cnt_const,ite_false] at h
  omega

theorem pigeon (F : List α) (vs : List β) (f : α → β)
    (range : ∀ x ∈ F, f x ∈ vs) (ne : 0<F.length) :
    ∃ v∈vs, F.length ≤ vs.length*cnt F (fun x => f x=v) := by
  apply Classical.byContradiction
  intro no
  have p : 0<vs.length := by
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp ne
    exact List.length_pos_of_mem (range x hx)
  have h := cnt_union F vs (fun v x => f x=v) (a:=vs.length) (b:=F.length-1)
    (fun v hv => by have q : ¬ F.length ≤ vs.length*cnt F (fun x => f x=v) :=
                      fun h => no ⟨v,hv,h⟩
                    omega)
  rw [cnt_yes _ (fun a ha => ⟨_,range a ha,rfl⟩)] at h
  have := Nat.le_of_mul_le_mul_left h p
  omega

theorem improve (F : List α) (vs : List β) (f : α → β) {y : β}
    (range : ∀ x ∈ F, f x ∈ vs) (mem : y∈vs) (size : 2*vs.length≤K)
    (low : 2*vs.length*cnt F (fun x => f x=y) < F.length) :
    ∃ v, (K+1)*F.length ≤ K*vs.length*cnt F (fun x => f x=v) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have dim : vs.length=(l++r).length+1 := by simp [e];omega
  have p : 0<vs.length := by omega
  have a := cnt_union F (l++r) (fun v x => f x=v) (a:=K*vs.length) (b:=(K+1)*F.length)
    (fun v _ => Nat.le_of_lt (Nat.lt_of_not_ge (fun h => no ⟨v,h⟩)))
  have b := cnt_or F (fun x => f x=y) (fun x => ∃ v∈l++r, f x=v)
  rw [cnt_yes _ (fun x hx => by
    have s := range x hx
    rw [e] at s
    simp only [List.mem_append,List.mem_cons] at s ⊢
    grind)] at b
  have c := Nat.mul_le_mul_left (K*vs.length) b
  rw [Nat.mul_add] at c
  have t := Nat.mul_lt_mul_of_pos_left low (by omega : 0<K)
  have d := Nat.mul_le_mul_right F.length size
  generalize cnt F (fun x => ∃ v∈l++r,f x=v)=u at *
  generalize cnt F (fun x => f x=y)=z at *
  rw [dim] at c d a t
  grind

theorem cap (C : List (Fin n)) (nd : C.Nodup) (x : Row n) :
    2^C.length*cnt (signs n) (agrees C x) ≤ 2^n := by
  induction C with
  | nil =>
    rw [List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans (cnt_le ..) (Nat.le_of_eq (sign_len _))
  | cons i C ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nd
    let flip (v : Row n) (j : Fin n) := if i=j then !(v j) else v j
    let R (v : Row n) := agrees C x v ∧ x i≠v i
    have a : cnt (signs n) (agrees (i::C) x) ≤ cnt (signs n) R := by
      apply cnt_inject (sign_nd _) flip
      · intro v w e
        funext j
        have h := congrFun e j
        by_cases q : i=j <;> simpa [flip,q] using h
      · intro v _ h
        refine ⟨sign_in _,?_,?_⟩
        · intro j hj
          have q : i≠j := by grind
          simpa [flip,q] using h j (by simp [hj])
        · simp [flip,h i (by simp)]
    have b : cnt (signs n) (agrees C x)=cnt (signs n) (agrees (i::C) x)+cnt (signs n) R := by
      apply cnt_pieces
      · intro v
        simp [agrees,R];grind
      · intro v u h
        exact h.2 (u i (by simp))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (ih unique)

noncomputable def unused (C w : List (Fin n)) := pick (ind n) (fun i => i ∈ w ∧ i ∉ C)
theorem unused_mem {C w : List (Fin n)} {i : Fin n} :
    i ∈ unused C w ↔ i ∈ w ∧ i ∉ C := by simp [unused,picked,ind]
theorem unused_nd (C w : List (Fin n)) :
    (unused C w).Nodup := nodup_pick _ (List.nodup_finRange _)
theorem unused_le (C w : List (Fin n)) :
    (unused C w).length≤w.length := List.Nodup.length_le_of_subset (unused_nd _ _)
      (fun _ h => (unused_mem.mp h).1)

structure Patch (A F : List (Row n)) (C : List (Fin n)) (x : Row n) : Prop where
  nd : F.Nodup
  sub : F ⊆ A
  ne : 0<F.length
  unique : C.Nodup
  fixed : ∀ z∈F, agrees C x z

def thick (F : List (Row n)) (C : List (Fin n)) (x : Row n) (q : Nat) :=
  ∀ w : List (Fin n), w.length≤q → ∀ y, agrees C x y →
    F.length ≤ 2^(q+1)*cnt F (agrees w y)

variable {A F : List (Row n)} {C : List (Fin n)} {x : Row n} {q : Nat}

theorem patch_cap (p : Patch A F C x) : 2^C.length*F.length≤2^n := by
  have h : F ⊆ pick (signs n) (agrees C x) := fun z hz =>
    picked.mpr ⟨sign_in _,p.fixed _ hz⟩
  have l := List.Nodup.length_le_of_subset p.nd h
  exact Nat.le_trans (Nat.mul_le_mul_left _ l) (cap C p.unique x)

theorem patch_step (p : Patch A F C x) (k : K=2^(q+1)) (h : ¬ thick F C x q) :
    ∃ G D y, Patch A G D y ∧ D.length≤C.length+q ∧
      (K+1)*(2^C.length*F.length) ≤ K*(2^D.length*G.length) := by
  have bad : ∃ w : List (Fin n), w.length≤q ∧ ∃ y, agrees C x y ∧
      2^(q+1)*cnt F (agrees w y) < F.length := by
    apply Classical.byContradiction
    intro no
    exact h (fun w l y g => Nat.le_of_not_gt (fun b => no ⟨w,l,y,g,b⟩))
  obtain ⟨w,l,y,a,b⟩ := bad
  let u := unused C w
  have ulen := Nat.le_trans (unused_le C w) l
  have z : cnt F (fun v => readAt u v=readAt u y) ≤ cnt F (agrees w y) := by
    apply cnt_mono
    intro v hv e i hi
    by_cases m : i∈C
    · exact (a i m).symm.trans (p.fixed v hv i m)
    · exact agree_read.mpr e.symm i (unused_mem.mpr ⟨hi,m⟩)
  have c : 2*(signs u.length).length≤2^(q+1) := by
    rw [sign_len,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ulen)
  have low := Nat.lt_of_le_of_lt (Nat.mul_le_mul c z) b
  obtain ⟨v,r⟩ := improve F _ (readAt u) (fun _ _ => sign_in _) (sign_in _) c low
  let G := pick F (fun h => readAt u h=v)
  let D := u++C
  have len : D.length=u.length+C.length := List.length_append
  have inc : (K+1)*(2^C.length*F.length) ≤ K*(2^D.length*G.length) := by
    rw [sign_len] at r
    unfold G
    rw [len,Nat.pow_add,length_pick,k]
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (2^C.length) r) _)
    · exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_of_eq (by ac_rfl)
  have ne : 0<G.length := Nat.pos_of_ne_zero (fun zero => by
    have pos := Nat.mul_pos (Nat.succ_pos K) (Nat.mul_pos (Nat.two_pow_pos C.length) p.ne)
    rw [zero,Nat.mul_zero,Nat.mul_zero] at inc;exact Nat.not_le_of_lt pos inc)
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp ne
  have nd : D.Nodup := List.nodup_append.mpr ⟨unused_nd ..,p.unique,
    fun i hi j hj e => (unused_mem.mp hi).2 (e.symm ▸ hj)⟩
  refine ⟨G,D,z,⟨nodup_pick _ p.nd,fun _ h => p.sub (picked.mp h).1,ne,nd,?_⟩,
    by change u.length≤q at ulen;omega,inc⟩
  intro t ht i hi
  rcases List.mem_append.mp hi with hu|hc
  · exact agree_read.mpr ((picked.mp hz).2.trans (picked.mp ht).2.symm) i hu
  · exact (p.fixed z (picked.mp hz).1 i hc).symm.trans (p.fixed t (picked.mp ht).1 i hc)

theorem regularize (nd : A.Nodup) (density : 2^n ≤ 2^d*A.length)
    (budget : ((2^(q+1)+1)*(d+1))*q≤s) :
    ∃ F C x, Patch A F C x ∧ C.length≤s ∧ thick F C x q ∧
      A.length≤2^C.length*F.length := by
  let K := 2^(q+1)
  let T := (K+1)*(d+1)
  have r : 0<K := Nat.two_pow_pos _
  have p : 0<A.length := Nat.pos_of_ne_zero (fun zero => by
    rw [zero,Nat.mul_zero] at density;have := Nat.two_pow_pos n;omega)
  apply Classical.byContradiction
  intro no
  have exists_step (i : Nat) (small : i≤T) :
      ∃ F C x, Patch A F C x ∧ C.length≤i*q ∧
        (K+1)^i*A.length ≤ K^i*(2^C.length*F.length) := by
    induction i with
    | zero =>
      refine ⟨A,[],fun _ => false,⟨nd,fun _ h => h,p,List.nodup_nil,by simp [agrees]⟩,?_⟩
      simp
    | succ i ih =>
      obtain ⟨F,C,x,h,l,b⟩ := ih (by omega)
      have lo : A.length≤2^C.length*F.length :=
        Nat.le_of_mul_le_mul_left
          (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ K) i)) b)
          (Nat.pow_pos r)
      have limit := Nat.le_trans l (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : i≤T)) budget)
      have bad : ¬thick F C x q := fun y => no ⟨F,C,x,h,limit,y,lo⟩
      obtain ⟨G,D,y,h',v,u⟩ := patch_step h (K:=K) rfl bad
      refine ⟨G,D,y,h',by rw [Nat.succ_mul];omega,?_⟩
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm _ (K+1),Nat.mul_assoc (K^i)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ b)
      rw [Nat.mul_right_comm (K^i),Nat.mul_assoc (K^i)]
      exact Nat.mul_le_mul_left _ u
  obtain ⟨F,C,x,h,_,b⟩ := exists_step T (Nat.le_refl _)
  have a : 2*K^(K+1)≤(K+1)^(K+1) := half (Nat.succ_pos _) (by simp)
  have w : 2^(d+1)*K^T ≤ (K+1)^T := by
    unfold T
    rw [Nat.pow_mul K,Nat.pow_mul (K+1),← Nat.mul_pow]
    exact Nat.pow_le_pow_left a _
  have u := Nat.le_trans (Nat.mul_le_mul_right A.length w) b
  rw [Nat.mul_comm (2^_),Nat.mul_assoc] at u
  have v := Nat.le_trans (Nat.le_of_mul_le_mul_left u (Nat.pow_pos r))
    (Nat.le_trans (patch_cap h) density)
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self d)) p) v

end PathWeaverFormal.Ranked
