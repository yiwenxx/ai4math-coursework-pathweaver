import PathWeaverFormal.Volume.Blocks

/-! Weighted pivot selection, followed by strict diagonal dominance on the light pivots. -/
namespace PathWeaverFormal.Volume
open PairConflict Jsp158
variable {N L r m i j k l : Nat} {A : Mat} {w : Nat → Nat} {xs : List Nat}

def Sparse (A : Mat) (w : Nat → Nat) (ps : List Nat) :=
  ∀ i ∈ ps, ∀ j ∈ ps, i≠j → A i j ≤ edge (w i)

def Hits (A : Mat) (w : Nat → Nat) (i p : Nat) := i=p ∨ edge (w i)<A i p

theorem edge_mono {x y : Nat} (h : x≤y) : edge x≤edge y :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

/-- Recurse on an ascending list, visiting the heaviest point first. -/
private theorem select (d : Data N L w A) (loc : ∀ i ∈ xs, i<N)
    (sorted : xs.Pairwise (fun i j => w i≤w j)) :
    ∃ ps, List.Sublist ps xs ∧ Sparse A w ps ∧ ∀ i ∈ xs, ∃ p ∈ ps, Hits A w i p := by
  induction xs with
  | nil => exact ⟨[],List.Sublist.refl _,by simp [Sparse],by simp⟩
  | cons i xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨ps,sub,small,hit⟩ := ih (fun k hk => loc _ (by simp [hk])) rest
    by_cases found : ∃ p ∈ ps, Hits A w i p
    · refine ⟨ps,sub.cons _,small,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|h
      · exact found
      · exact hit k h
    · have off (p) (hp : p ∈ ps) : A i p ≤ edge (w i) :=
        Nat.le_of_not_gt (fun gt => found ⟨p,hp,Or.inr gt⟩)
      refine ⟨i::ps,sub.cons_cons _,?_,?_⟩
      · intro a ha b hb ne
        rcases List.mem_cons.mp ha with rfl|h <;> rcases List.mem_cons.mp hb with rfl|g
        · exact False.elim (ne rfl)
        · exact off _ g
        · rw [d.symmetric _ _ (loc _ (by simp [sub.subset h])) (loc _ (by simp))]
          exact Nat.le_trans (off a h) (edge_mono (first a (sub.subset h)))
        · exact small a h b g ne
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact ⟨_,by simp,Or.inl rfl⟩
        · obtain ⟨p,hp,v⟩ := hit a h
          exact ⟨p,by simp [hp],v⟩

private theorem sum_sub {ys : List Nat} (s : List.Sublist xs ys) (f : Nat → Nat) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction s with
  | slnil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons];omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons];omega

private def light (L : Nat) (w : Nat → Nat) (xs : List Nat) :=
  xs.filter (fun i => 16*w i ≤ L)

private theorem split_cost (L : Nat) (w : Nat → Nat) (xs : List Nat) :
    L*xs.length ≤ L*(light L w xs).length + 16*(xs.map w).sum ∧
    8*((light L w xs).map (fun i => edge (w i))).sum ≤ L*(xs.map w).sum := by
  unfold light
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases h : 16*w i ≤ L
    · have t := Nat.mul_le_mul_right (w i) h
      rw [Nat.mul_assoc] at t
      simp only [List.filter_cons,decide_eq_true h,ite_true,List.length_cons,List.map_cons,
        List.sum_cons,Nat.mul_add,Nat.mul_one,edge,cut] at *
      omega
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false,List.length_cons,
        List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem pivots (d : Data N L w A) (rank : RankLE N A r) :
    ∃ ps : List Nat, ps.length≤r+64 ∧ (∀ p ∈ ps, p<N) ∧
      ∀ i, i<N → ∃ p ∈ ps, Hits A w i p := by
  let rel (i j : Nat) := decide (w i≤w j)
  let ys := (List.range N).mergeSort rel
  have perm : List.Perm ys (List.range N) := List.mergeSort_perm _ _
  have sorted : ys.Pairwise (fun i j => w i≤w j) := by
    have h := List.pairwise_mergeSort (le:=rel)
      (by intro a b c; simp [rel];omega) (by intro a b;simp [rel];omega) (List.range N)
    simpa [ys,rel] using h
  obtain ⟨ps,sub,sparse,hit⟩ := select d
    (fun i hi => List.mem_range.mp (perm.mem_iff.mp hi)) sorted
  have loc (p) (hp : p ∈ ps) : p<N := List.mem_range.mp (perm.mem_iff.mp (sub.subset hp))
  refine ⟨ps,?_,loc,fun i hi => hit _ (perm.mem_iff.mpr (List.mem_range.mpr hi))⟩
  have total := sum_sub sub w
  rw [(perm.map w).sum_nat] at total
  have cap := Nat.le_trans total d.mass
  have cost := split_cost L w ps
  have ls : List.Sublist (light L w ps) ps := List.filter_sublist
  have nd := ls.nodup (sub.nodup (perm.nodup_iff.mpr List.nodup_range))
  have dl (i) (hi : i ∈ light L w ps) := loc i (ls.subset hi)
  have mass : ((light L w ps).map (fun i => edge (w i))).sum < cut L := by
    have t := Nat.le_trans cost.2 (Nat.mul_le_mul_left L cap)
    have u : 0<L*L := Nat.mul_pos d.pos d.pos
    rw [show L*(4*L)=4*(L*L) by ac_rfl] at t
    unfold cut
    omega
  have f := free_of_small nd dl (fun i hi => d.diag _ (dl i hi))
    (fun i hi j hj => sparse i (ls.subset hi) j (ls.subset hj)) mass
  have n := Nat.mul_le_mul_left L (rank _ nd dl f)
  apply Nat.le_of_mul_le_mul_left _ d.pos
  rw [Nat.mul_add,Nat.mul_comm L 64]
  omega

private theorem collision {p : Nat} (d : Data N L w A) (hi : i<N) (hj : j<N)
    (ne : i≠j) (wi : m≤w i) (wj : m≤w j) (hp : p<N)
    (u : Hits A w i p) (v : Hits A w j p) :
    4*unit m < sq N A i j := by
  have g : edge m < cut L := by
    rcases u with rfl|x
    · rcases v with rfl|y
      · exact False.elim (ne rfl)
      · exact Nat.lt_of_le_of_lt (edge_mono wj) (Nat.lt_of_lt_of_le y (d.cap _ _ hj hp))
    · exact Nat.lt_of_le_of_lt (edge_mono wi) (Nat.lt_of_lt_of_le x (d.cap _ _ hi hp))
  have big (a) (ha : a<N) (wa : m≤w a) (h : Hits A w a p) : edge m<A a p := by
    rcases h with eq|x
    · rw [← eq,d.diag a ha];exact g
    · exact Nat.lt_of_le_of_lt (edge_mono wa) x
  have x := big i hi wi u
  have y := big j hj wj v
  have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (edge m) (Nat.le_of_lt x))
    (Nat.mul_lt_mul_of_pos_left y (by omega : 0<A i p))
  rw [show edge m * edge m = 4*unit m by
    unfold edge unit;rw [show 4=2*2 by decide];ac_rfl] at t
  exact Nat.lt_of_lt_of_le t (via A i j hp)

/-- All monochromatic pairs in a sampled block go through a common pivot,
possibly outside the block. This is why the powers precede restriction. -/
theorem safe {p : Nat → Nat} (d : Data N L w A)
    (ok : ∀ i, i<N → p i<N ∧ Hits A w i (p i)) : Legal N p := by
  intro a b hb last
  have q := Window.ap (w:=w) a b hb last
  have bad {m i j k l} (t : Window N w m i j k l) (ne : i≠j) (e : p i=p j) :
      4*unit m < sq N A i j := by
    obtain ⟨hi,hj,_,_,wi,wj,_,_⟩ := t.bounds
    exact collision d hi hj ne wi wj (ok _ hi).1 (ok _ hi).2 (by rw [e];exact (ok _ hj).2)
  have three {m i j k l} (t : Window N w m i j k l) (u : i≠j) (v : i≠k)
      (x : p i=p j) (y : p i=p k) : False := by
    have b1 := bad t u x
    have b2 := bad t.bc v y
    exact no_star d t (by omega) (by omega)
  have two {m i j k l} (t : Window N w m i j k l) (u : i≠j) (v : k≠l)
      (x : p i=p j) (y : p k=p l) : False :=
    no_matching d t (bad t u x) (bad t.bc.ab.cd.bc v y)
  have t1 := three q (by omega) (by omega)
  have t2 := three q.cd (by omega) (by omega)
  have t3 := three q.bc.cd (by omega) (by omega)
  have t4 := three q.ab.bc.cd (by omega) (by omega)
  have m1 := two q (by omega) (by omega)
  have m2 := two q.bc (by omega) (by omega)
  have m3 := two q.cd.bc (by omega) (by omega)
  unfold AtLeastThreeColors
  grind only

theorem rounding (d : Data N L w A) (rank : RankLE N A r) : h N ≤ r+64 := by
  obtain ⟨ps,sz,loc,hit⟩ := pivots d rank
  have all (i) : ∃ j, i<N → j ∈ ps ∧ Hits A w i j := by
    by_cases hi : i<N
    · obtain ⟨j,hj,v⟩ := hit _ hi
      exact ⟨j,fun _ => ⟨hj,v⟩⟩
    · exact ⟨0,fun hn => False.elim (hi hn)⟩
  let p i := Classical.choose (all i)
  have good (i) (hi : i<N) : p i ∈ ps ∧ Hits A w i (p i) :=
    Classical.choose_spec (all i) hi
  have valid := safe (p:=p) d (fun i hi => ⟨loc _ (good i hi).1,(good i hi).2⟩)
  let c i := ps.idxOf (p i)
  have bd (i) (hi : i<N) : c i<ps.length := List.idxOf_lt_length_of_mem (good i hi).1
  have reflect (i j) (hi : i<N) (hj : j<N) (e : c i=c j) : p i=p j := by
    have a : ps[c i]'(bd i hi)=p i := List.getElem_idxOf (bd i hi)
    have b : ps[c j]'(bd j hj)=p j := List.getElem_idxOf (bd j hj)
    have ix : (⟨c i,bd i hi⟩ : Fin ps.length) = ⟨c j,bd j hj⟩ := Fin.ext e
    exact a.symm.trans ((congrArg ps.get ix).trans b)
  apply Nat.le_trans _ sz
  apply conflict_iff.mpr
  exact ⟨Same p,legal_iff_independent.mp valid,c,bd,fun i j lt hj =>
    reflect i j (Nat.lt_trans lt hj) hj⟩

end PathWeaverFormal.Volume
