import PathWeaverFormal.PairConflict

/-!
Ordinary row rank over the rationals for a nonnegative integer matrix.
Injectivity on natural coefficients suffices: clear denominators in a
rational relation, then move its negative terms to the opposite side.
-/
namespace PathWeaverFormal.Volume
open PairConflict

abbrev Mat := Nat → Nat → Nat
variable {N r L : Nat} {A : Mat} {xs : List Nat} {w : Nat → Nat}

def Free (N : Nat) (A : Mat) (xs : List Nat) : Prop :=
  ∀ f g : Nat → Nat, (∀ j, j<N →
    (xs.map (fun i => f i * A i j)).sum = (xs.map (fun i => g i * A i j)).sum) →
    ∀ i ∈ xs, f i = g i

def RankLE (N : Nat) (A : Mat) (r : Nat) : Prop :=
  ∀ xs : List Nat, xs.Nodup → (∀ i ∈ xs, i<N) → Free N A xs → xs.length ≤ r

private theorem single (a : Nat → Nat) {i : Nat} (nd : xs.Nodup) (hi : i ∈ xs) :
    (xs.map (fun k => (if k=i then 1 else 0) * a k)).sum = a i := by
  induction xs with
  | nil => simp at hi
  | cons k xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with eq|mem
    · subst k
      have zero (ys : List Nat) (no : i ∉ ys) :
          (ys.map (fun j => (if j=i then 1 else 0) * a j)).sum = 0 := by
        induction ys with
        | nil => simp
        | cons y ys ih =>
          simp at no
          simp [Ne.symm no.1,ih no.2]
      rw [List.map_cons,List.sum_cons,zero xs out]
      simp
    · have ne : k≠i := fun e => out (e.symm ▸ mem)
      simp [ne,ih tail mem]

theorem rank_of_rows {c : Nat → Nat} (bd : Bounded N r c)
    (rows : ∀ i k j, c i=c k → A i j=A k j) : RankLE N A r := by
  intro xs nd loc free
  have inj (i k) (hi : i ∈ xs) (hk : k ∈ xs) (eq : c i=c k) : i=k := by
    have h := free (fun x => if x=i then 1 else 0) (fun x => if x=k then 1 else 0)
      (fun j _ => by
        rw [single (fun z => A z j) nd hi,single (fun z => A z j) nd hk]
        exact rows i k j eq) i hi
    apply Classical.byContradiction
    intro ne
    simp [ne] at h
  have distinct (ys : List Nat) (sub : ys ⊆ xs) (d : ys.Nodup) : (ys.map c).Nodup := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp d
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih (fun z hz => sub (by simp [hz])) tail⟩
      intro hit
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
      exact out ((inj z y (sub (by simp [hz])) (sub (by simp)) eq) ▸ hz)
  have sub : xs.map c ⊆ List.range r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (bd _ (loc x hx))
  simpa using (distinct xs (fun _ h => h) nd).length_le_of_subset sub

theorem largest (v : Nat → Nat) {i : Nat} (hi : i ∈ xs) :
    ∃ j ∈ xs, ∀ k ∈ xs, v k ≤ v j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a ys ih =>
    by_cases h : ∀ k ∈ ys, v k ≤ v a
    · exact ⟨a,by simp,by intro k hk;rcases List.mem_cons.mp hk with rfl|t;exact Nat.le_refl _;exact h _ t⟩
    · obtain ⟨b,hb,gt⟩ : ∃ b ∈ ys, v a < v b := by
        apply Classical.byContradiction
        intro no
        exact h (fun k hk => Nat.le_of_not_gt (fun g => no ⟨k,hk,g⟩))
      obtain ⟨j,hj,m⟩ := ih hb
      refine ⟨j,by simp [hj],?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|t
      · exact Nat.le_trans (Nat.le_of_lt gt) (m _ hb)
      · exact m _ t

private theorem tail_bound (f g a p : Nat → Nat) (m : Nat)
    (dif : ∀ k ∈ xs, f k ≤ g k + m) (small : ∀ k ∈ xs, a k ≤ p k) :
    (xs.map (fun k => f k * a k)).sum ≤
      (xs.map (fun k => g k * a k)).sum + m * (xs.map p).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := Nat.mul_le_mul_right (a i) (dif i (by simp))
    rw [Nat.add_mul] at h
    have := Nat.mul_le_mul_left m (small i (by simp))
    have t := ih (fun k hk => dif k (by simp [hk])) (fun k hk => small k (by simp [hk]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

/-- Strict column diagonal dominance on a principal submatrix certifies row independence. -/
theorem free_of_small (nd : xs.Nodup) (loc : ∀ i ∈ xs, i<N)
    (diag : ∀ i ∈ xs, A i i=L)
    (off : ∀ i ∈ xs, ∀ j ∈ xs, i≠j → A i j≤w i)
    (mass : (xs.map w).sum<L) : Free N A xs := by
  have impossible (f g : Nat → Nat) (eq : ∀ j, j<N →
      (xs.map (fun i => f i * A i j)).sum = (xs.map (fun i => g i * A i j)).sum)
      (j) (hj : j ∈ xs) (gt : g j < f j)
      (dif : ∀ k ∈ xs, g k ≤ f k + (f j-g j)) : False := by
    let m := f j-g j
    have pos : 0<m := Nat.sub_pos_of_lt gt
    have perm := List.perm_cons_erase hj
    have tail : j ∉ xs.erase j := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
    have sub (k) (hk : k ∈ xs.erase j) : k ∈ xs := perm.mem_iff.mpr (by simp [hk])
    have h := tail_bound (xs:=xs.erase j) g f (fun k => A k j) w m
      (fun k hk => dif k (sub k hk))
      (fun k hk => off k (sub k hk) j hj (fun e => tail (e ▸ hk)))
    rw [(perm.map w).sum_nat,List.map_cons,List.sum_cons] at mass
    have lt := Nat.mul_lt_mul_of_pos_left (show ((xs.erase j).map w).sum<L by omega) pos
    have e := eq j (loc _ hj)
    rw [(perm.map (fun k => f k * A k j)).sum_nat,
      (perm.map (fun k => g k * A k j)).sum_nat,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons,diag j hj] at e
    have split : f j * L = g j * L + m * L := by
      rw [← Nat.add_mul,show g j + m = f j by unfold m at *;omega]
    omega
  intro f g eq i hi
  obtain ⟨j,hj,mx⟩ := largest (fun k => max (f k-g k) (g k-f k)) hi
  have top := mx i hi
  by_cases x : g j < f j
  · exact False.elim (impossible f g eq j hj x (by intro k hk;have := mx k hk;omega))
  by_cases y : f j < g j
  · exact False.elim (impossible g f (fun z hz => (eq z hz).symm) j hj y
      (by intro k hk;have := mx k hk;omega))
  omega

end PathWeaverFormal.Volume
