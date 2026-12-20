import PathWeaverFormal.IsolatedSamples

/-!
Finite product estimates, and a common small collection of tables.
No independence between tests at different input points is used.
-/
namespace PathWeaverFormal.ShellTables
open Classical FiniteTables
variable {α β : Type} {A Q m t d : Nat}

theorem all_rows (xs : List α) (P : Fin m → α → Prop)
    (often : ∀ i, xs.length ≤ A*cnt xs (P i)) :
    (samples xs m).length ≤ A^m * cnt (samples xs m) (fun v => ∀ i, P i (v i)) := by
  induction m with
  | zero => simp [samples,cnt]
  | succ m ih =>
    have rest := ih (fun j => P j.succ) (fun j => often _)
    rw [length_samples,Nat.pow_succ',Nat.pow_succ' (m := A),samples,
      rect xs _ (P 0) (fun v => ∀ j, P j.succ (v j)) _
      (fun x v => ⟨fun h => ⟨h 0,fun j => h j.succ⟩,fun h i => Fin.cases h.1 h.2 i⟩)]
    rw [length_samples] at rest
    exact Nat.le_trans (Nat.mul_le_mul (often 0) rest) (Nat.le_of_eq (by ac_rfl))

noncomputable def totalHits (P : Fin m → α → Prop) (v : Fin m → α) :=
  cnt (List.finRange m) (fun i => P i (v i))

/-- A tail bound for different tests on different rows. -/
theorem rare_rows (xs : List α) (P : Fin m → α → Prop) (few : ∀ i, Q*cnt xs (P i) ≤ xs.length)
    (t : Nat) : Q^t * cnt (samples xs m) (fun v => t ≤ totalHits P v) ≤ (2*xs.length)^m := by
  induction m generalizing t with
  | zero => cases t <;> simp [totalHits,samples,cnt]
  | succ m ih =>
    let R := fun i : Fin m => P i.succ
    cases t with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_le,cnt_const,ite_true,length_samples]
      exact Nat.pow_le_pow_left (by omega) _
    | succ t =>
      let a (v : Fin (m+1) → α) := t+1≤totalHits R (fun i => v i.succ)
      let b (v : Fin (m+1) → α) := P 0 (v 0) ∧ t≤totalHits R (fun i => v i.succ)
      have bound : cnt (samples xs (m+1)) (fun v => t+1≤totalHits P v) ≤
          cnt (samples xs (m+1)) a + cnt (samples xs (m+1)) b := by
        apply Nat.le_trans _ (cnt_or _ _ _)
        apply cnt_mono
        intro v _ h
        unfold a b totalHits R at *
        rw [List.finRange_succ,cnt_cons,cnt_map] at h
        by_cases yes : P 0 (v 0)
        · rw [ite_eq_left yes] at h
          exact Or.inr ⟨yes,Nat.le_of_succ_le_succ h⟩
        · rw [ite_eq_right yes,Nat.add_zero] at h
          exact Or.inl h
      apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
      rw [samples,
        rect xs _ (fun _ => True) (fun v => t+1≤totalHits R v) a (by simp [a]),
        rect xs _ (P 0) (fun v => t≤totalHits R v) b (by simp [b]),
        cnt_const,ite_true,Nat.mul_add,Nat.pow_succ' (m := 2*xs.length),Nat.mul_assoc 2 xs.length,Nat.two_mul (xs.length*_ )]
      apply Nat.add_le_add
      · rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (ih R (fun j => few _) _)
      · rw [Nat.pow_succ' (m := Q)]
        apply Nat.le_trans _ (Nat.mul_le_mul (few 0) (ih R (fun j => few _) t))
        exact Nat.le_of_eq (by ac_rfl)

/-- One table simultaneously supplies a usable family and fewer than d
    exceptional family indices at each input. -/
theorem batch (xs : List α) (inputs : List β) (P R : β → α → Prop)
    (pos : 0<xs.length) (pa : 0<A) (size : 4*inputs.length≤2^d)
    (good : ∀ x ∈ inputs, xs.length ≤ A*cnt xs (P x))
    (bad : ∀ x ∈ inputs, 2*(A*d)*cnt xs (R x) ≤ xs.length) :
    ∃ f : Fin (A*d) → α, ∀ x ∈ inputs, (∃ j, P x (f j)) ∧
      cnt (List.finRange (A*d)) (fun i => R x (f i)) < d := by
  let pool := samples xs (A*d)
  let miss (x : β) (v : Fin (A*d) → α) := ∀ i, ¬P x (v i)
  let many (x : β) (v : Fin (A*d) → α) := d ≤ successes v (R x)
  let fail (x : β) (v : Fin (A*d) → α) := miss x v ∨ many x v
  have len : pool.length = xs.length^(A*d) := length_samples _ _
  have prob (x : β) (hx : x ∈ inputs) :
      2^d*cnt pool (fail x) ≤ 2*pool.length := by
    have empty : 2^d*cnt pool (miss x) ≤ pool.length := by
      have sum := cnt_neg xs (P x)
      have base := half (x := cnt xs (fun z => ¬P x z)) (y := cnt xs (P x)) pa
        (by rw [sum]; exact good x hx)
      rw [sum] at base
      rw [len]
      unfold pool miss
      rw [cnt_all xs (fun z => ¬P x z),Nat.pow_mul,Nat.pow_mul xs.length,← Nat.mul_pow]
      exact Nat.pow_le_pow_left base _
    have excess : 2^d*cnt pool (many x) ≤ pool.length := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := d))
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (tail xs (R x) (A*d) d))
      rw [Nat.mul_left_comm,← Nat.mul_pow,len]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by rw [← Nat.mul_assoc]; exact bad x hx) _)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (cnt_or pool (miss x) (many x)))
    rw [Nat.mul_add]; omega
  have union := cnt_union _ _ _ prob
  apply Classical.byContradiction
  intro no
  have full : cnt pool (fun v => ∃ x ∈ inputs, fail x v)=pool.length := by
    apply List.length_filter_eq_length_iff.mpr
    intro v _
    apply @decide_eq_true _ (propDecidable _)
    apply Classical.byContradiction
    intro ok
    exact no ⟨v,fun x hx => ⟨Classical.byContradiction (fun none =>
      ok ⟨x,hx,Or.inl (fun i h => none ⟨i,h⟩)⟩),Nat.lt_of_not_ge fun h => ok ⟨x,hx,Or.inr h⟩⟩⟩
  rw [full,← Nat.mul_assoc] at union
  have bound := Nat.le_of_mul_le_mul_right union (by rw [len]; exact Nat.pow_pos pos)
  have := Nat.pow_pos (by decide : 0<2) (n := d)
  omega

/-- A short list hits every large set in a prescribed small family. -/
theorem hitting {g u : Nat} (hm : 0<m) (hg : 0<g) (targets : List (Fin m → Prop))
    (size : 2*targets.length≤2^u) :
    ∃ ids : Fin (g*u) → Fin m, ∀ P ∈ targets, m≤g*cnt (List.finRange m) P → ∃ i, P (ids i) := by
  let xs := List.finRange m
  have len : xs.length=m := by simp [xs]
  let miss (P : Fin m → Prop) (v : Fin (g*u) → Fin m) :=
    m≤g*cnt xs P ∧ ∀ i, ¬P (v i)
  have one (P) (_ : P ∈ targets) :
      2^u * cnt (samples xs (g*u)) (miss P) ≤ m^(g*u) := by
    by_cases large : m ≤ g*cnt xs P
    · apply Nat.le_trans (Nat.mul_le_mul_left _ (cnt_mono
        (Q := fun v => ∀ i, ¬P (v i)) (fun _ _ h => h.2)))
      have comp := cnt_neg xs P
      rw [len] at comp
      have sq := half hg (Nat.le_trans (Nat.le_of_eq comp) large)
      rw [comp] at sq
      rw [cnt_all xs (fun z => ¬P z),Nat.pow_mul,Nat.pow_mul m,← Nat.mul_pow]
      exact Nat.pow_le_pow_left sq _
    · unfold miss
      simp only [large,false_and,cnt_const]
      simp
  have whole := cnt_union _ _ _ one
  apply Classical.byContradiction
  intro no
  have full : cnt (samples xs (g*u)) (fun v => ∃ P ∈ targets, miss P v)=m^(g*u) := by
    rw [← show (samples xs (g*u)).length=m^(g*u) by rw [length_samples,len]]
    apply List.length_filter_eq_length_iff.mpr
    intro v _
    apply @decide_eq_true _ (propDecidable _)
    apply Classical.byContradiction
    intro free
    exact no ⟨v,fun P hp big => Classical.byContradiction fun none =>
      free ⟨P,hp,big,fun j h => none ⟨j,h⟩⟩⟩
  rw [full] at whole
  have := Nat.le_of_mul_le_mul_right whole (Nat.pow_pos hm)
  have := Nat.pow_pos (by decide : 0<2) (n := u)
  omega

end PathWeaverFormal.ShellTables
