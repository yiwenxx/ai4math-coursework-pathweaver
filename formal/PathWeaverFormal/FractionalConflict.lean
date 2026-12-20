import PathWeaverFormal.PairConflict
import PathWeaverFormal.FiniteTables

/-!
Integer certificates for the linear relaxation. Multiplicities encode
rational weights, avoiding a real LP library. No choice of a single
conflict graph is assumed to give a lower bound for all colorings.
-/
namespace PathWeaverFormal.FractionalConflict
open Classical Jsp158 PairConflict FiniteTables

variable {N r b : Nat}

def Clique (N : Nat) (S : Nat × Nat → Prop) (A : Nat → Prop) : Prop :=
  ∀ i j, i<j → j<N → A i → A j → S (i,j)

def MultiCover (N b : Nat) (S : Nat × Nat → Prop) (sets : List (Nat → Prop)) : Prop :=
  (∀ A ∈ sets, Clique N S A) ∧ ∀ i, i<N → b ≤ cnt sets (fun A => A i)

/-- There is always an integral cover of weight h(N). -/
theorem integral_cover (N : Nat) :
    ∃ S sets, Independent N S ∧ MultiCover N 1 S sets ∧ sets.length=h N := by
  obtain ⟨S,ind,c,bd,pr⟩ := conflict_iff.mp (Nat.le_refl (h N))
  let sets := (List.range (h N)).map (fun j i => c i=j)
  refine ⟨S,sets,ind,⟨?_,?_⟩,by simp [sets]⟩
  · intro A ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact fun i k lt cap hi hk => pr i k lt cap (hi.trans hk.symm)
  · intro i hi
    have mem : (fun x => c x=c i) ∈ sets := List.mem_map.mpr ⟨_,List.mem_range.mpr (bd _ hi),rfl⟩
    unfold cnt
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,@decide_eq_true _ (propDecidable _) rfl⟩)

private theorem hit_all {α : Type} (xs : List α) (pos : 0<xs.length) (P : Nat → α → Prop)
    {k d : Nat} (cover : ∀ i, i<N → xs.length ≤ k*cnt xs (P i))
    (hk : 0<k) (hd : N<2^d) :
    ∃ seq ∈ samples xs (k*d), ∀ i, i<N → ∃ j, P i (seq j) := by
  let miss (i : Nat) (v : Fin (k*d) → α) := ∀ j, ¬P i (v j)
  have small (i) (hi : i ∈ List.range N) :
      2^d*cnt (samples xs (k*d)) (miss i) ≤ xs.length^(k*d) := by
    have sum := cnt_neg xs (P i)
    have h := half (x := cnt xs (fun a => ¬ P i a)) (y := cnt xs (P i)) hk
      (by rw [sum]; exact cover i (List.mem_range.mp hi))
    rw [sum] at h
    unfold miss
    rw [cnt_all xs (fun a => ¬P i a),Nat.pow_mul,Nat.pow_mul xs.length,← Nat.mul_pow]
    exact Nat.pow_le_pow_left h _
  have union := cnt_union _ _ _ small
  rw [List.length_range] at union
  apply Classical.byContradiction
  intro no
  have all : cnt (samples xs (k*d)) (fun v => ∃ i ∈ List.range N, miss i v) =
      xs.length^(k*d) := by
    rw [← length_samples]
    apply List.length_filter_eq_length_iff.mpr
    intro v hv
    apply @decide_eq_true _ (propDecidable _)
    apply Classical.byContradiction
    intro none
    exact no ⟨v,hv,fun i hi => Classical.byContradiction fun h =>
      none ⟨i,List.mem_range.mpr hi,fun j hj => h ⟨j,hj⟩⟩⟩
  rw [all] at union
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos pos)) union

/-- Clearing denominators, a cover of weight at most k can be rounded
    at a factor 1 + floor(log₂ N). -/
theorem rounding {S : Nat × Nat → Prop} {sets : List (Nat → Prop)} {k : Nat}
    (hn : 0<N) (ind : Independent N S) (cover : MultiCover N b S sets)
    (hb : 0<b) (cost : sets.length≤k*b) : h N ≤ k*(N.log2+1) := by
  have nonempty := Nat.le_trans (cover.2 _ hn) (cnt_le sets _)
  have pos := Nat.lt_of_lt_of_le hb nonempty
  have hk : 0<k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le pos cost)
  obtain ⟨seq,mem,hit⟩ := hit_all (N := N) sets pos (fun i A => A i)
    (fun i hi => Nat.le_trans cost (Nat.mul_le_mul_left k (cover.2 i hi))) hk Nat.lt_log2_self
  let pick (i : Nat) := if hi : i<N then Classical.choose (hit i hi) else
    ⟨0,Nat.mul_pos hk (Nat.succ_pos _)⟩
  have sits (i) (hi : i<N) : seq (pick i) i := by
    unfold pick
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hit i hi)
  apply conflict_iff.mpr
  refine ⟨S,ind,fun i => (pick i).val,fun _ _ => (pick _).isLt,?_⟩
  intro i j lt cap eq
  have e : pick i=pick j := Fin.ext eq
  exact cover.1 _ (mem_samples.mp mem (pick j)) i j lt cap
    (e ▸ sits i (by omega)) (sits j cap)

theorem weighted_cover {ws : List Nat} {den : Nat}
    {S : Nat × Nat → Prop} {sets : List (Nat → Prop)}
    (cover : MultiCover N b S sets) (within : ∀ i ∈ ws, i<N)
    (cap : ∀ A, Clique N S A → cnt ws A≤den) :
    b*ws.length ≤ sets.length*den := by
  have bound (xs : List Nat) (ok : ∀ i ∈ xs, i<N) :
      b*xs.length ≤ (sets.map (cnt xs)).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have add (ys : List (Nat → Prop)) :
          (ys.map (cnt (i::xs))).sum = (ys.map (cnt xs)).sum + cnt ys (fun A => A i) := by
        induction ys with
        | nil => rfl
        | cons A ys step =>
          rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,cnt_cons,cnt_cons,step]
          by_cases hit : A i <;> simp [hit] <;> omega
      rw [List.length_cons,Nat.mul_succ,add]
      exact Nat.add_le_add (ih (fun j hj => ok _ (by simp [hj]))) (cover.2 i (ok i (by simp)))
  apply Nat.le_trans (bound ws within)
  have hi (ys : List (Nat → Prop)) (all : ∀ A ∈ ys, Clique N S A) :
      (ys.map (cnt ws)).sum ≤ ys.length*den := by
    induction ys with
    | nil => simp
    | cons A ys ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun B h => all _ (by simp [h]))) (cap _ (all A (by simp)))
  exact hi _ cover.1

/-- A dual certificate must be furnished for every admissible S. The
    vertex weights (represented by repetitions) may depend on S. -/
theorem dual_lower {L : Nat}
    (witness : ∀ S, Independent N S → ∃ (weights : List Nat) (den : Nat),
      0<den ∧ L*den≤weights.length ∧ (∀ i ∈ weights, i<N) ∧
      ∀ A, Clique N S A → cnt weights A≤den) : L≤h N := by
  obtain ⟨S,sets,ind,cover,len⟩ := integral_cover N
  obtain ⟨ws,den,pos,lo,within,cap⟩ := witness S ind
  have cost := weighted_cover cover within cap
  rw [Nat.one_mul,len] at cost
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans lo cost) pos

def ThreeFree (M : Nat) (A : Nat → Prop) :=
  ∀ a d, 0<d → a+2*d<M → A a → A (a+d) → A (a+2*d) → False

private theorem greatest (M : Nat) :
    ∃ t, (∃ A, ThreeFree M A ∧ cnt (List.range M) A=t) ∧
      ∀ A, ThreeFree M A → cnt (List.range M) A ≤ t := by
  have nonempty : ∃ A, ThreeFree M A := ⟨fun _ => False,by simp [ThreeFree]⟩
  have bound (A : Nat → Prop) : cnt (List.range M) A≤M := by
    simpa using cnt_le (List.range M) A
  suffices ∀ t, (∀ A, ThreeFree M A → cnt (List.range M) A≤t) →
      ∃ n, (∃ A, ThreeFree M A ∧ cnt (List.range M) A=n) ∧
        ∀ A, ThreeFree M A → cnt (List.range M) A≤n from this M (fun A _ => bound A)
  intro t
  induction t with
  | zero =>
    intro le
    obtain ⟨A,ha⟩ := nonempty
    exact ⟨0,⟨A,ha,Nat.eq_zero_of_le_zero (le _ ha)⟩,le⟩
  | succ t ih =>
    intro le
    by_cases eq : ∃ A, ThreeFree M A ∧ cnt (List.range M) A=t+1
    · exact ⟨t+1,eq,le⟩
    apply ih
    intro A ha
    have := le _ ha
    exact Nat.le_of_not_gt (fun lt => eq ⟨A,ha,by omega⟩)

/-- Maximum size of a three-term-progression-free subset of [0,M). -/
noncomputable def r3 (M : Nat) := Classical.choose (greatest M)

theorem r3_spec (M : Nat) :
    (∃ A, ThreeFree M A ∧ cnt (List.range M) A=r3 M) ∧
    ∀ A, ThreeFree M A → cnt (List.range M) A≤r3 M :=
  Classical.choose_spec (greatest M)

def prefixLength (N : Nat) := (2*N+2)/3

theorem prefix_free {S : Nat × Nat → Prop} (ind : Independent N S)
    {A : Nat → Prop} (cl : Clique N S A) : ThreeFree (prefixLength N) A := by
  intro a d pos last x y z
  unfold prefixLength at last
  have eq := ind a d pos (by omega) (a,a+d) (a,a+2*d) (by simp [Six]) (by simp [Six])
    (cl a _ (by omega) (by omega) x y) (cl a _ (by omega) (by omega) x z)
  have := congrArg Prod.snd eq
  dsimp at this
  omega

theorem prefix_dual {S : Nat × Nat → Prop} {sets : List (Nat → Prop)}
    (ind : Independent N S) (cover : MultiCover N b S sets) :
    b*prefixLength N ≤ sets.length*r3 (prefixLength N) := by
  have within : ∀ i ∈ List.range (prefixLength N), i<N := by
    simp only [List.mem_range,prefixLength]; omega
  simpa using weighted_cover cover within
    (fun _ cl => (r3_spec _).2 _ (prefix_free ind cl))

theorem lower (N : Nat) : prefixLength N ≤ h N*r3 (prefixLength N) := by
  obtain ⟨S,sets,ind,cover,len⟩ := integral_cover N
  simpa [len] using prefix_dual ind cover

#print axioms lower
#print axioms integral_cover
#print axioms rounding
#print axioms dual_lower
end PathWeaverFormal.FractionalConflict
