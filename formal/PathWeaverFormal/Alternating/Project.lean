import PathWeaverFormal.Alternating.Merge

/-! The spreading map acts on arbitrary bounded vectors, including outputs of prior layers. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette SignMoments ProjectionTails UniformProjection Spread

variable {β : Type} {D B m n s : Nat}

def spreadFactor := 2*contrast

theorem norm_diff {x y : Point D} (hx : Inside B x) (hy : Inside B y) :
    norm (diff x y) ≤ D*(2*B)^2 := by
  have h (i : Fin D) : sq (diff x y i) ≤ (2*B)^2 := by
    have := hx i
    have := hy i
    unfold sq diff
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  simpa only [norm,total_const,List.length_finRange] using total_mono (List.finRange D) h

theorem positive {x y : Point D} (hne : x≠y) : 0<norm (diff x y) := by
  apply Nat.lt_of_not_ge
  intro no
  apply hne
  funext i
  have h := Nat.le_trans (abs_le_norm _ i) no
  unfold diff at h;omega

theorem dot_bound {x : Point D} (hx : Inside B x) (v : Fin D → Bool) :
    (dot x v).natAbs≤D*B := by
  suffices ∀ xs : List (Fin D), (zs xs (term x v)).natAbs≤xs.length*B from
    by simpa [dot] using this (List.finRange D)
  intro xs
  induction xs with
  | nil => simp [zs]
  | cons i xs ih =>
    rw [zs_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ ih
    have := hx i
    cases h : v i <;> simp [term,h] <;> omega

def signal (V : β → Cloud m n) (e : Fin s) : Rel β := fun a b c z =>
  (∀ i, Line (V a i) (V b i) (V c i) (V z i)) ∧
    Dense concentration (Moderate spreadFactor (weight e.val) (V b) (V c))

theorem project_all (xs : List β) (X : β → Point D)
    (hd : 0<D) (hn : 131072≤n) (len : m*n=16384*D)
    (scales : n*(D*(2*B)^2)<2^s) (bounded : ∀ x ∈ xs, Inside B (X x)) :
    ∃ V : β → Cloud m n, (∀ x ∈ xs, ∀ i, Inside (D*B) (V x i)) ∧
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs, aligned X a b c z → ∃ e : Fin s, signal V e a b c z := by
  obtain ⟨A,proj⟩ := uniform hd len (D*(2*B)^2)
  let V x := rows (project A (X x))
  refine ⟨V,fun x hx _ _ => dot_bound (bounded x hx) _,?_⟩
  intro a _ b hb c hc l _ rel
  let v := diff (X b) (X c)
  have pos : 0<norm v := positive rel.2
  have small : norm v≤D*(2*B)^2 := norm_diff (bounded b hb) (bounded c hc)
  obtain ⟨top,many⟩ := proj v pos small
  obtain ⟨z,bands⟩ := block_band (project A v) pos hn
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small) scales) top many
  have eq (i : Fin m) : dist (V b i) (V c i)=norm (rows (project A v) i) := by
    unfold dist
    apply congrArg
    funext j
    exact (dot_diff _ _ _).symm
  let e : Fin s := ⟨z.val/2,by omega⟩
  refine ⟨e,?_,?_⟩
  · intro i j
    exact ⟨linear (a:=X a) (b:=X b) (c:=X c) (fun k => (rel.1 k).1) _,
      linear (a:=X b) (b:=X c) (c:=X l) (fun k => (rel.1 k).2) _⟩
  · apply Nat.le_trans bands
    apply Nat.mul_le_mul_left
    apply cnt_mono
    intro i _ hit
    unfold Moderate
    rw [eq,weight,side,← Nat.pow_add]
    refine ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (by change z.val/2+z.val/2≤z.val;omega)) hit.1,?_⟩
    apply Nat.le_trans hit.2
    rw [spreadFactor,Nat.mul_comm 2 contrast,Nat.mul_assoc,← Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by change z.val≤z.val/2+z.val/2+1;omega))

end PathWeaverFormal.Alternating
