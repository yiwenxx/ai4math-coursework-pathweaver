import PathWeaverFormal.GridSelection

/-!
A shifted reduction at one dyadic scale. Equality of the two *outer*
quotients modulo three guarantees that interpolation at thirds commutes
with reduction. This also handles exceptionally large steps.
-/
namespace PathWeaverFormal.ResidueBins
open Classical FiniteTables GridSelection BlockSelector DigitPalette

variable {k w D R H : Nat}

def gap (a b : Nat) := a-b+(b-a)
def width (k w : Nat) := k*(16*w)
def offset (w : Nat) (i : Fin k) := i.val*(16*w)+8*w
def bucket (w : Nat) (i : Fin k) (x : Nat) : Fin 3 :=
  ⟨((x+offset w i)/width k w)%3, Nat.mod_lt _ (by decide)⟩
def residue (w : Nat) (i : Fin k) (x : Nat) := (x+offset w i)%width k w
def unsafeAt (w : Nat) (i : Fin k) (x : Nat) :=
  (x/(16*w)+i.val)%k = k-1

theorem width_pos (hk : 0<k) (hw : 0<w) : 0<width k w :=
  Nat.mul_pos hk (by omega)

private theorem between {a b c d B : Nat} (pos : 0<B)
    (line : 2*a+d=3*b ∧ a+2*d=3*c) (bins : a/B%3=d/B%3) :
    a%B+c%B=2*(b%B) ∧ b%B+d%B=2*(c%B) := by
  let u := 2*(a/B/3*B) + d/B/3*B + a/B%3*B
  let v := a/B/3*B + 2*(d/B/3*B) + a/B%3*B
  have split (x : Nat) : x=x%B+3*(x/B/3*B)+x/B%3*B := by
    have e := Nat.mod_add_div (x/B) 3
    have f := congrArg (fun z : Nat => z*B) e
    rw [Nat.add_mul,Nat.mul_assoc] at f
    have h := Nat.mod_add_div x B
    rw [Nat.mul_comm B] at h
    omega
  have l := split a
  have r := split d
  rw [← bins] at r
  have ra := Nat.mod_lt a pos
  have rd := Nat.mod_lt d pos
  have qb : b%B=b-u := by
    have e : b=b-u+(2*(a/B/3)+d/B/3+a/B%3)*B := by
      simp only [Nat.add_mul,Nat.mul_assoc]
      unfold u
      omega
    have low : b-u<B := by unfold u; omega
    exact (congrArg (fun x : Nat => x%B) e).trans (by
      simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt low])
  have qc : c%B=c-v := by
    have e : c=c-v+(a/B/3+2*(d/B/3)+a/B%3)*B := by
      simp only [Nat.add_mul,Nat.mul_assoc]
      unfold v
      omega
    have low : c-v<B := by unfold v; omega
    exact (congrArg (fun x : Nat => x%B) e).trans (by
      simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt low])
  unfold u at qb
  unfold v at qc
  omega

theorem interpolate {a b c d : Nat} (hw : 0<w) (i : Fin k)
    (line : a+c=2*b ∧ b+d=2*c) (bins : bucket w i a=bucket w i d) :
    residue w i a+residue w i c=2*residue w i b ∧
    residue w i b+residue w i d=2*residue w i c :=
  between (width_pos (Nat.zero_lt_of_lt i.isLt) hw)
    (a := a+offset w i) (b := b+offset w i) (c := c+offset w i) (d := d+offset w i)
    (by omega) (congrArg Fin.val bins)

theorem retain {a b c d : Nat} (hw : 0<w) (i : Fin k)
    (line : a+c=2*b ∧ b+d=2*c) (bins : bucket w i a=bucket w i d)
    (short : gap b c < 2*w) : gap (residue w i b) (residue w i c) = gap b c := by
  have rel := interpolate hw i line bins
  have pos := width_pos (Nat.zero_lt_of_lt i.isLt) hw
  have large : 16*w ≤ width k w := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
  let B := width k w
  let x := a+offset w i
  let y := d+offset w i
  change 0<B at pos
  have near : x<y+6*w ∧ y<x+6*w := by unfold x y; unfold gap at short; omega
  have mod : x/B%3=y/B%3 := congrArg Fin.val bins
  have cmp (s t : Nat) (st : s<t+6*w) : s/B≤t/B+1 := by
    have f := Nat.div_add_mod t B
    have lt := Nat.mod_lt t pos
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.succ_mul,Nat.mul_comm (t/B)]
    change 16*w≤B at large
    omega
  have eq : x/B=y/B := by
    have := cmp x y near.1
    have := cmp y x near.2
    omega
  have l := Nat.div_add_mod x B
  have r := Nat.div_add_mod y B
  rw [eq] at l
  change residue w i a + _ = _ ∧ _ at rel
  have balance : residue w i a + d = residue w i d + a := by
    change x%B + d = y%B + a
    unfold x y at *
    omega
  unfold gap
  omega

private theorem unique {i j : Fin k} {x : Nat} (u : unsafeAt w i x)
    (v : unsafeAt w j x) : i=j := by
  have ip := i.isLt
  have jp := j.isLt
  have cmp (s t : Fin k) (a : Nat) (eq : (a+s.val)%k=(a+t.val)%k) : t.val≤s.val := by
    have h := Nat.div_add_mod (a+s.val) k
    have f := Nat.div_add_mod (a+t.val) k
    rw [eq] at h
    by_cases le : (a+t.val)/k ≤ (a+s.val)/k
    · have := Nat.mul_le_mul_left k le
      omega
    · have := Nat.mul_le_mul_left k (Nat.lt_of_not_ge le)
      rw [Nat.mul_succ] at this
      omega
  exact Fin.ext (Nat.le_antisymm (cmp _ _ _ (v.trans u.symm)) (cmp _ _ _ (u.trans v.symm)))

theorem shift (x : Fin D → Nat) (w : Nat) (room : D<k*(H+1)) :
    ∃ i : Fin k, cnt (List.finRange D) (fun j => unsafeAt w i (x j)) ≤ H := by
  let S (i : Fin k) (j : Fin D) := unsafeAt w i (x j)
  let X := List.finRange D
  apply Classical.byContradiction
  intro no
  have lower (is : List (Fin k)) (nd : is.Nodup) :
      is.length*(H+1) ≤ cnt X (fun j => ∃ i ∈ is, S i j) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
      have add (ys : List (Fin D)) :
          cnt ys (fun j => ∃ z ∈ i::is, S z j) =
          cnt ys (fun j => ∃ z ∈ is, S z j) + cnt ys (S i) := by
        induction ys with
        | nil => rfl
        | cons y ys step =>
          rw [cnt_cons,cnt_cons,cnt_cons,step]
          by_cases own : S i y
          · have n : ¬∃ z ∈ is, S z y := by
              rintro ⟨z,hz,h⟩
              exact miss ((unique h own) ▸ hz)
            have u : ∃ z ∈ i::is, S z y := ⟨i,by simp,own⟩
            rw [ite_eq_left u,ite_eq_right n,ite_eq_left own]; omega
          · by_cases h : ∃ z ∈ is, S z y <;> simp [own,h] <;> omega
      rw [List.length_cons,Nat.succ_mul,add]
      exact Nat.add_le_add (ih rest) (Nat.lt_of_not_ge (fun h => no ⟨i,h⟩))
  have bottom := Nat.le_trans (lower _ (List.nodup_finRange k)) (cnt_le _ _)
  simp only [X,List.length_finRange] at bottom
  exact Nat.not_le_of_lt room bottom

private theorem away {x : Nat} (hw : 0<w) (i : Fin k) (safe : ¬ unsafeAt w i x) :
    8*w ≤ residue w i x ∧ residue w i x+8*w<width k w := by
  have hk := Nat.zero_lt_of_lt i.isLt
  let u := x/(16*w)+i.val
  let v := x%(16*w)+(u%k)*(16*w)+8*w
  have eq : x+offset w i = v + u/k*width k w := by
    have e := congrArg (fun z => z*(16*w)) (Nat.mod_add_div u k)
    change (u%k+k*(u/k))*(16*w) = u*(16*w) at e
    rw [Nat.add_mul,Nat.mul_comm k,Nat.mul_assoc] at e
    unfold v offset width
    have f : u*(16*w) = x/(16*w)*(16*w)+i.val*(16*w) := Nat.add_mul _ _ _
    have l := Nat.mod_add_div x (16*w)
    rw [Nat.mul_comm (16*w)] at l
    omega
  have rem := Nat.mod_lt x (by omega : 0<16*w)
  have bound : u%k+2≤k := by
    change u%k≠k-1 at safe
    have := Nat.mod_lt u hk
    omega
  have high : v+8*w<width k w := by
    have h := Nat.mul_le_mul_right (16*w) bound
    rw [Nat.add_mul] at h
    unfold v width; omega
  have low : 8*w≤v := by unfold v; omega
  unfold residue
  rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show v<width k w by omega)]
  exact ⟨low,high⟩

theorem same {a b c d : Nat} (hw : 0<w) (i : Fin k)
    (line : a+c=2*b ∧ b+d=2*c) (short : gap b c < 2*w)
    (safe : ¬ unsafeAt w i a) : bucket w i a=bucket w i d := by
  have margin := away hw i safe
  let x := a+offset w i
  let y := d+offset w i
  let B := width k w
  have pos : 0<B := width_pos (Nat.zero_lt_of_lt i.isLt) hw
  have near : x<y+6*w ∧ y<x+6*w := by unfold x y; unfold gap at short; omega
  change 8*w≤x%B ∧ x%B+8*w<B at margin
  have e := Nat.mod_add_div x B
  rw [Nat.mul_comm B] at e
  have eq : y/B=x/B := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]; omega
    · rw [Nat.le_div_iff_mul_le pos]; omega
  exact Fin.ext (congrArg (fun z : Nat => z%3) eq.symm)

def cost (D k R H : Nat) := k*((D*3)^(R+H)+1)

/-- One shift and one sparse ternary code suffice at each scale. -/
theorem label (hd : 0<D) (hw : 0<w) (room : D<k*(H+1)) (R : Nat) :
    ∃ f : (Fin D → Nat) → Fin (cost D k R H),
      ∀ a b c d : Fin D → Nat, (∀ j, a j+c j=2*b j ∧ b j+d j=2*c j) →
      cnt (List.finRange D) (fun j => 2*w ≤ gap (b j) (c j)) ≤ R →
      f a=f d → ∃ i : Fin k, ∀ j, bucket w i (a j)=bucket w i (d j) := by
  obtain ⟨c,hc⟩ := sparseWords (by decide : 0<3) hd (R+H)
  let pick (x : Fin D → Nat) := Classical.choose (shift x w room)
  let vec (x : Fin D → Nat) (j : Fin D) := bucket w (pick x) (x j)
  refine ⟨fun x => join (pick x) (c (vec x)),?_⟩
  intro a b v d line few eq
  obtain ⟨e,code⟩ := join_inj eq
  have ne : cnt (List.finRange D) (fun j => vec a j≠vec d j) ≤ R+H := by
    apply Nat.le_trans _ (Nat.le_trans
      (cnt_or (List.finRange D) (fun j => 2*w ≤ gap (b j) (v j))
        (fun j => unsafeAt w (pick a) (a j)))
      (Nat.add_le_add few (Classical.choose_spec (shift a w room))))
    apply cnt_mono
    intro j _ h
    by_cases lt : gap (b j) (v j)<2*w
    · apply Or.inr
      apply Classical.byContradiction
      intro safe
      apply h
      unfold vec
      rw [← e]
      exact same hw _ (line j) lt safe
    · exact Or.inl (by omega)
  have out := hc _ _ code (covered_of_count hd ne)
  refine ⟨pick a,fun j => ?_⟩
  have h := congrFun out j
  unfold vec at h
  rwa [← e] at h

/-- Select a dyadic band containing many steps, with few steps above it. -/
theorem band {s : Nat} (v : Fin D → Nat) (small : ∀ i, v i < 2^k)
    (room : k*s ≤ R) (many : R<cnt (List.finRange D) (fun i => 1≤v i)) :
    ∃ z : Fin k, cnt (List.finRange D) (fun j => 2*2^z.val≤v j) ≤ R ∧
      s < cnt (List.finRange D) (fun j => 2^z.val≤v j ∧ v j<2*2^z.val) := by
  let X := List.finRange D
  let tail (u : Nat) := cnt X (fun i => 2^u≤v i)
  have zero : tail k = 0 := by
    have e : (fun i => 2^k≤v i) = fun _ => False :=
      funext (fun i => propext ⟨fun h => (Nat.not_le_of_lt (small i)) h,False.elim⟩)
    simp [tail,e,cnt_const]
  apply Classical.byContradiction
  intro no
  have bound (a : Nat) (ha : a≤k) : tail (k-a) ≤ a*s := by
    induction a with
    | zero => simp [zero]
    | succ a ih =>
      let j := k-(a+1)
      have up : cnt X (fun i => 2*2^j≤v i) ≤ a*s := by
        have h := ih (by omega)
        rw [show k-a=j+1 by unfold j; omega] at h
        unfold tail at h
        rwa [Nat.pow_succ'] at h
      have mid : cnt X (fun i => 2^j≤v i ∧ v i<2*2^j) ≤ s :=
        Nat.le_of_not_gt fun bad => no ⟨⟨j,by unfold j; omega⟩,
          Nat.le_trans up (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) room),bad⟩
      rw [Nat.succ_mul]
      apply Nat.le_trans _ (Nat.le_trans (cnt_or _ _ _) (Nat.add_le_add up mid))
      apply cnt_mono
      intro i _ hi
      change 2^j≤v i at hi
      by_cases h : 2*2^j≤v i
      · exact Or.inl h
      · exact Or.inr ⟨hi,by omega⟩
  have h := bound k (Nat.le_refl k)
  simp only [tail,Nat.sub_self,Nat.pow_zero] at h
  exact Nat.not_le_of_lt many (Nat.le_trans h room)

end PathWeaverFormal.ResidueBins
