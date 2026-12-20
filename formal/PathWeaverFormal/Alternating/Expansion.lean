import PathWeaverFormal.Alternating.Fold

/-! Sharp volume comparison for the three events sampled in the reverse direction. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Sift Empirical ProjectionTails

variable {n e r a Q g B C T : Nat}
def expanded (a e Q r C : Nat) (v : Point n) :=
  ∃ u, near a e Q r u ∧ dist u v≤C*weight e

def carryCost (n a Q C : Nat) := (n*(2*(C+2)+1))^(exceptionCost a Q C)
def enlargement (n a Q C : Nat) := 2*Q^(extra a Q C)*carryCost n a Q C

theorem enlargement_pos (hn : 0<n) (hq : 0<Q) (a C : Nat) :
    0<enlargement n a Q C :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hq))
    (Nat.pow_pos (Nat.mul_pos hn (Nat.succ_pos _)))

private theorem carry_list (hn : 0<n) (a e Q r C : Nat) :
    ∃ code : Point n → Fin (carryCost n a Q C), ∀ x y,
      expanded a e Q r C x → expanded a e Q r C y →
      folded e x=folded e y → code x=code y → x=y := by
  let R := exceptionCost a Q C
  have ids (x : Point n) : ∃ f : Fin R → Fin n, expanded a e Q r C x →
      ∀ i, carry e (x i)≠0 → ∃ j, f j=i := by
    by_cases h : expanded a e Q r C x
    · obtain ⟨v,hv,le⟩ := h
      obtain ⟨f,ok⟩ := GridSelection.covered_of_count hn (small_exception hv.2.2 le)
      refine ⟨f,fun _ i diff => ok i ?_⟩
      apply Classical.byContradiction
      intro no
      have h : (v i-x i).natAbs<width a e := Nat.lt_of_not_ge (fun t => no (Or.inr t))
      exact diff (zero_carry e (stable (hv.1 i) (fun t => no (Or.inl t)) h).1)
    · exact ⟨fun _ => ⟨0,hn⟩,fun t => False.elim (h t)⟩
  let f x := Classical.choose (ids x)
  let tag (x : Point n) (i : Fin n) : Fin (2*(C+2)+1) :=
    ⟨(carry e (x i)+(C+2:Nat)).toNat%(2*(C+2)+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have exact_tag (x) (h : expanded a e Q r C x) (i : Fin n) :
      (tag x i).val=(carry e (x i)+(C+2:Nat)).toNat := by
    obtain ⟨v,hv,le⟩ := h
    have b := small_carry (e:=e) (C:=C) (u:=v i) (v:=x i) (hv.1 i)
      (Nat.le_trans (single_le (i:=i) (xs:=List.finRange n) (by simp)
        (fun j => sq (v j-x j))) le)
    exact Nat.mod_eq_of_lt (by omega)
  let code (x : Point n) := word R (fun j => join (f x j) (tag x (f x j)))
  have agree (x y) (hx : expanded a e Q r C x) (hy : expanded a e Q r C y)
      (h : code x=code y) (i) (t : carry e (x i)≠0) : carry e (x i)=carry e (y i) := by
    obtain ⟨j,hj⟩ := Classical.choose_spec (ids x) hx i t
    obtain ⟨eq,val⟩ := join_inj (congrFun (word_inj R h) j)
    change f x j=i at hj
    rw [← eq,hj] at val
    have l := congrArg Fin.val val
    rw [exact_tag x hx,exact_tag y hy] at l
    have b (z : Point n) (hz : expanded a e Q r C z) : (carry e (z i)).natAbs≤C+2 := by
      obtain ⟨v,hv,le⟩ := hz
      exact small_carry (hv.1 i) (Nat.le_trans
        (single_le (i:=i) (xs:=List.finRange n) (by simp) (fun j => sq (v j-z j))) le)
    have := b x hx
    have := b y hy
    omega
  refine ⟨code,?_⟩
  intro x y hx hy w h
  funext i
  have same : carry e (x i)=carry e (y i) := by
    by_cases p : carry e (x i)=0
    · by_cases q : carry e (y i)=0
      · exact p.trans q.symm
      · exact (agree y x hy hx h.symm i q).symm
    · exact agree x y hx hy h i p
  have z : wrap e (x i)=wrap e (y i) := congrFun w i
  have b := recover e (x i)
  rw [z,same,recover] at b
  exact b.symm

theorem expansion (hn : 0<n) (opt : Best n e Q r) (hq : 0<Q)
    (size : n≤2^(3*a)) (C : Nat) (xs : List (Point n)) (nd : xs.Nodup) :
    cnt xs (expanded a e Q r C)≤supply n a e Q r*enlargement n a Q C := by
  obtain ⟨code,inj⟩ := carry_list hn a e Q r C
  let l := pick xs (expanded a e Q r C)
  let f (y : Point n) := (folded e y,code y)
  have h : (l.map f).Nodup := by
    apply map_nodup (nodup_pick _ nd)
    intro x hx y hy eq
    exact inj x y (picked.mp hx).2 (picked.mp hy).2 (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  let target := grid (layer n e (r+extra a Q C)) (List.finRange (carryCost n a Q C))
  have sub : l.map f ⊆ target := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,hu,le⟩ := (picked.mp hy).2
    exact grid_mem.mpr ⟨thicker size hu le,by simp⟩
  have b := List.Nodup.length_le_of_subset h sub
  unfold target at b
  rw [List.length_map,grid_length,List.length_finRange] at b
  apply Nat.le_trans b
  have t := Nat.le_trans (opt.expand hq (k:=extra a Q C) (Nat.le_refl _))
    (Nat.mul_le_mul_right _ (abundant opt hq size))
  apply Nat.le_trans (Nat.mul_le_mul_right (carryCost n a Q C) t)
  exact Nat.le_of_eq (by unfold enlargement supply;ac_rfl)


def offset (x y : Point n) : Point n := fun i => x i-y i

theorem invert (x y : Point n) : offset x (offset x y)=y := by
  funext i;unfold offset;omega

theorem offset_inj (x : Point n) : Function.Injective (offset x) := by
  intro y z h
  exact (invert x y).symm.trans ((congrArg (offset x) h).trans (invert x z))

theorem volume_at (hn : 0<n) (opt : Best n e (ratio g) r) (size : n≤2^(3*a))
    (C : Nat) {x : Point n} (hx : Inside B x) :
    let l := box n (B+side e)
    let Y := supply n a e (ratio g) r
    cnt l (fun y => near a e (ratio g) r (offset x y))=Y ∧
    cnt l (fun y => expanded a e (ratio g) r C (offset x y))≤Y*enlargement n a (ratio g) C ∧
    q g*cnt l (fun y => deep e r (offset x y)) ≤ Y := by
  intro l Y
  refine ⟨Nat.le_antisymm ?_ ?_,?_,?_⟩
  · apply cnt_inject (box_nd _ _) (offset x) (offset_inj x)
    intro y _ t
    exact ⟨in_layer.mpr ⟨t.1,t.2.1⟩,t.2.2⟩
  · apply cnt_inject (layer_nd _ _ _) (offset x) (offset_inj x)
    intro y hy t
    obtain ⟨i,b⟩ := in_layer.mp hy
    refine ⟨mem_box.mpr ?_,by rw [invert];exact ⟨i,b,t⟩⟩
    intro j
    have := hx j
    have := i j
    unfold offset;omega
  · have nd : (l.map (offset x)).Nodup :=
      map_nodup (box_nd _ _) (fun _ _ _ _ h => offset_inj x h)
    have := expansion hn opt (ratio_pos _) size C _ nd
    rw [cnt_map] at this
    exact this
  · apply Nat.le_trans _ (sparse opt size)
    apply Nat.mul_le_mul_left
    apply cnt_inject (box_nd _ _) (offset x) (offset_inj x)
    exact fun _ _ t => ⟨mem_box.mpr t.1,t⟩

end PathWeaverFormal.Alternating
