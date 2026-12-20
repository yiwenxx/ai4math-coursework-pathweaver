import PathWeaverFormal.Ranked.Reservoir.Distinct

/-!
One choice of rows supplies witnesses simultaneously against every
possible response to the completed right input.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {F : List α → List α} {P Q w H U : List α} {V : List (List α)}

theorem batch_from (pos : 0<V.length) (nd : U.Nodup) (pz : 0<z)
    (space : 16*z≤U.length) (test : List (List α)) (num : 4*test.length≤2^d)
    (small : ∀ w∈test, separate w Q →
      2^d*mass (words V k) (words U (2*z)) (blocked F s P Q w [] ) ≤ V.length^k*U.length^(2*z)) :
    ∃ A∈words V k, ∃ Y∈words U (2*z), z≤(uniq Y).length ∧
      ∀ w∈test, separate w Q → ¬blocked F s P Q w [] A Y := by
  let X := words V k
  let T := words U (2*z)
  let E (w : List α) (A : List (List α)) (Y : List α) :=
    separate w Q ∧ blocked F s P Q w [] A Y
  let bad (Y : List α) := (uniq Y).length<z
  have ex : X.length=V.length^k := word_len _ _
  have et : T.length=U.length^(2*z) := word_len _ _
  have p : 0<X.length*T.length := by
    rw [ex,et]
    exact Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos (by omega))
  have bound : 4*mass X T (fun A Y => ∃ w∈test, E w A Y) ≤ X.length*T.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (mass_union X T test E (B:=X.length*T.length) ?_))
    · rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ num
    · intro w hw
      by_cases a : separate w Q
      · simp only [E,a,true_and,ex,et]
        exact small w hw a
      · simp [E,a,mass,cnt_const,total_const]
  have few : 4*(X.length*cnt T bad) ≤ X.length*T.length := by
    rw [Nat.mul_left_comm,et]
    exact Nat.mul_le_mul_left _ (enough nd pz space)
  apply Classical.byContradiction
  intro no
  have every : X.length*T.length ≤ X.length*cnt T bad +
      mass X T (fun A Y => ∃ w∈test, E w A Y) := by
    rw [←total_const,←total_const X (cnt T bad),mass,←total_add]
    apply sum_on
    intro A hA
    apply Nat.le_trans _ (cnt_or T bad (fun Y => ∃ w∈test,E w A Y))
    apply Nat.le_of_eq
    symm
    apply cnt_yes
    intro Y hY
    by_cases b : bad Y
    · exact Or.inl b
    right
    apply Classical.byContradiction
    intro u
    exact no ⟨A,hA,Y,hY,Nat.le_of_not_gt b,fun w hw v f => u ⟨w,hw,v,f⟩⟩
  omega

theorem batch (ok : Ready F s k L P Q V) (nd : U.Nodup) (pz : 0<z)
    (space : 16*z≤U.length) (rate : 8*(2*z)*s≤U.length)
    (test : List (List α)) (short : ∀ w∈test, w.length≤L)
    (num : 4*test.length≤2^d) (time : 2*d≤k) :
    ∃ A∈words V k, ∃ Y∈words U (2*z), z≤(uniq Y).length ∧
      ∀ w∈test, separate w Q → ¬blocked F s P Q w [] A Y := by
  apply batch_from ok.pos nd pz space test num
  intro w hw a
  exact decay ok nd rate (short _ hw) a time (Nat.le_refl _)
    (by simp only [List.length_nil,Nat.zero_add];exact Nat.mul_le_mul_right _ time)

theorem flatten_bound {A : List (List α)} (a : A⊆V) (h : ∀ v∈V, v.length≤L) :
    A.flatten.length≤A.length*L := by
  induction A with
  | nil => simp
  | cons v A ih =>
    obtain ⟨hv,ha⟩ := List.cons_subset.mp a
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ L]
    exact Nat.add_le_add (h v hv) (ih ha)

theorem reserve_from (short : ∀ v∈V, v.length≤L) (free : ∀ v∈V, separate v P)
    (test : List (List α)) (clean : separate U P) (room : Q.length+k*L≤z)
    (rows : ∃ A∈words V k, ∃ Y∈words U (2*z), z≤(uniq Y).length ∧
      ∀ w∈test, separate w Q → ¬blocked F s P Q w [] A Y) :
    ∃ Z : List α, Z.Nodup ∧ Z.length=z ∧ ∀ w∈test, separate w Z →
      ∃ X : List α, X.Nodup ∧ X.length=s ∧ w⊆X ∧ separate X Z ∧ F X⊆Z := by
  obtain ⟨A,ha,Y,hy,u,h⟩ := rows
  obtain ⟨la,sa⟩ := word_mem.mp ha
  have fitA := flatten_bound sa short
  rw [la] at fitA
  obtain ⟨Z,n,e,sub,cap⟩ := fit (Q++A.flatten) Y (by rw [List.length_append];omega) u
  refine ⟨Z,n,e,?_⟩
  intro w hw sep
  have q : separate w Q := fun i hi hq => sep i hi (sub (List.mem_append_left _ hq))
  have existsRow : ∃ v∈A, deep F s P Q w ([]++A.flatten++Y) v := by
    apply Classical.byContradiction
    intro no
    exact h w hw q (fun v hv a => no ⟨v,hv,a⟩)
  obtain ⟨v,hv,X,nx,sz,hp,hq,rfl,_⟩ := existsRow
  refine ⟨X,nx,sz,fun _ a => hp (List.mem_append_right _ a),?_,fun _ a =>
    sub (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hv,a⟩))⟩
  intro i hi iz
  have ip : i∉P := by
    intro b
    rcases List.mem_append.mp (cap iz) with a|a
    · rcases List.mem_append.mp a with c|c
      · exact hq i hi (List.mem_append_left _ c)
      obtain ⟨v,hv,iv⟩ := List.mem_flatten.mp c
      exact free _ (sa hv) i iv b
    · exact clean i ((word_mem.mp hy).2 a) b
  apply hq i hi
  rcases List.mem_append.mp (cap iz) with a|a
  · rcases List.mem_append.mp a with c|c
    · exact List.mem_append_left _ c
    exact List.mem_append_right _ (trim_in.mpr ⟨by simp [c],fun e =>
      (List.mem_append.mp e).elim ip (fun t => sep i t iz)⟩)
  exact List.mem_append_right _ (trim_in.mpr ⟨by simp [a],fun e =>
    (List.mem_append.mp e).elim ip (fun t => sep i t iz)⟩)

theorem reserve (ok : Ready F s k L P Q V) (nd : U.Nodup) (pz : 0<z)
    (space : 16*z≤U.length) (rate : 8*(2*z)*s≤U.length)
    (test : List (List α)) (short : ∀ w∈test, w.length≤L)
    (num : 4*test.length≤2^d) (time : 2*d≤k) (clean : separate U P) (room : Q.length+k*L≤z) :
    ∃ Z : List α, Z.Nodup ∧ Z.length=z ∧ ∀ w∈test, separate w Z →
      ∃ X : List α, X.Nodup ∧ X.length=s ∧ w⊆X ∧ separate X Z ∧ F X⊆Z := by
  exact reserve_from ok.short ok.free test clean room (batch ok nd pz space rate test short num time)

end
end PathWeaverFormal.Ranked.Reservoir
