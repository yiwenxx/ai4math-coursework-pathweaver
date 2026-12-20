import PathWeaverFormal.LatticeNet
import PathWeaverFormal.ProjectionTails

/-!
One integer sign matrix works for every lattice direction in a given
ball. The packing argument keeps the number of rows linear in dimension.
-/
namespace PathWeaverFormal.UniformProjection
open Classical FiniteTables Shell SignMoments ProjectionTails LatticeNet

variable {D M w t : Nat}

def times (j : Nat) (x : Point D) (i : Fin D) := (j : Int)*x i
def diff (x y : Point D) (i : Fin D) := x i-y i

theorem sq_scale (j : Nat) (x : Int) : sq (j*x)=j^2*sq x := by
  simp only [sq,Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_two]; ac_rfl

theorem norm_scale (j : Nat) (x : Point D) : norm (times j x)=j^2*norm x := by
  unfold norm times
  simp only [sq_scale,total_mul]

theorem dot_scale (j : Nat) (x : Point D) (v : Fin D → Bool) :
    dot (times j x) v=(j : Int)*dot x v := by
  unfold dot
  rw [← zs_mul]
  apply zs_congr
  intro i _
  cases h : v i <;> simp [term,times,h,Int.mul_neg]

theorem dot_diff (x y : Point D) (v : Fin D → Bool) :
    dot (diff x y) v=dot x v-dot y v := by
  have e : (fun i => term (diff x y) v i + term y v i) = term x v := by
    funext i; cases h : v i <;> simp [term,diff,h] <;> omega
  have u := congrArg (zs (List.finRange D)) e
  rw [zs_add] at u
  unfold dot; omega

theorem power_scale (j : Nat) (x : Point D) (A : Matrix M D) :
    power (times j x) A=j^2*power x A := by
  unfold power
  have e : project A (times j x)=times j (project A x) := funext (fun _ => dot_scale _ _ _)
  rw [e,norm_scale]

theorem power_triangle (x y : Point D) (A : Matrix M D) :
    power x A ≤ 2*power (diff x y) A+2*power y A := by
  have eq : dist (project A x) (project A y)=power (diff x y) A := by
    unfold dist power
    apply congrArg
    exact funext (fun i => (dot_diff x y (A i)).symm)
  have h := norm_le (project A x) (project A y)
  rw [eq] at h
  exact h

private theorem zero (x : Point D) (z : norm x=0) (A : Matrix M D) : power x A=0 := by
  have e : times 0 x=x := by
    funext i
    have := abs_le_norm x i
    unfold times; omega
  have h := power_scale 0 x A
  rw [e] at h
  simpa using h

def active (x : Point D) (A : Matrix M D) (i : Fin M) := norm x≤2*amp x (A i)

private theorem choose_matrix (xs : List (Point D)) (size : xs.length≤2^(60*D))
    (hd : 0<D) (len : M=16384*D) :
    ∃ A : Matrix M D, ∀ x ∈ xs, power x A≤64*M*norm x ∧
      (0<norm x → 64*D<cnt (List.finRange M) (active x A)) := by
  have hm : 0<M := by omega
  let bad (x : Point D) (A : Matrix M D) :=
    64*M*norm x<power x A ∨ (0<norm x ∧ cnt (List.finRange M) (active x A)≤64*D)
  let pool := matrices M D
  have prob (x : Point D) (_ : x ∈ xs) : 2^(64*D)*cnt pool (bad x) ≤ 2*pool.length := by
    by_cases z : norm x=0
    · have no : bad x=(fun _ => False) := funext fun A => propext (by simp [bad,z,zero x z A])
      rw [no,cnt_const];simp
    have pos : 0<norm x := by omega
    let u (A : Matrix M D) := 64*M*norm x ≤ power x A
    let v A := cnt (List.finRange M) (active x A)≤64*D
    have top : 2^(64*D)*cnt pool u≤pool.length := Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : 64*D≤M))) (high x pos hm)
    have bot : 2^(64*D)*cnt pool v≤pool.length := low x pos (by omega)
    have below : cnt pool (bad x)≤cnt pool u+cnt pool v := by
      apply Nat.le_trans _ (cnt_or _ _ _)
      apply cnt_mono
      intro A _ b
      exact b.imp Nat.le_of_lt And.right
    apply Nat.le_trans (Nat.mul_le_mul_left _ below)
    rw [Nat.mul_add]; omega
  have all := cnt_union _ _ _ prob
  have pos : 0<pool.length := by
    unfold pool matrices signs
    rw [length_samples,length_samples];exact Nat.pow_pos (Nat.pow_pos (by decide))
  apply Classical.byContradiction
  intro none
  have full : cnt pool (fun A => ∃ x ∈ xs, bad x A)=pool.length := by
    apply List.length_filter_eq_length_iff.mpr
    intro A _
    apply @decide_eq_true _ (propDecidable _)
    apply Classical.byContradiction
    intro ok
    exact none ⟨A,fun x h => ⟨Nat.le_of_not_gt fun u => ok ⟨x,h,Or.inl u⟩,
      fun p => Nat.lt_of_not_ge fun l => ok ⟨x,h,Or.inr ⟨p,l⟩⟩⟩⟩
  rw [full,← Nat.mul_assoc] at all
  have small := Nat.le_of_mul_le_mul_right all pos
  have upper := Nat.mul_le_mul_right 2 size
  rw [← Nat.pow_succ] at upper
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1<2)
    (by omega : 60*D+1<64*D)) (Nat.le_trans small upper)

private theorem max_on_list {α : Type} (xs : List α) (f : α → Nat) (ne : ∃ x, x ∈ xs) :
    ∃ x ∈ xs, ∀ y ∈ xs, f y≤f x := by
  induction xs with
  | nil => simp at ne
  | cons a xs ih =>
    by_cases some : ∃ x, x ∈ xs
    · obtain ⟨b,hb,le⟩ := ih some
      by_cases lo : f a≤f b
      · refine ⟨b,List.mem_cons_of_mem _ hb,fun y h => ?_⟩
        rcases List.mem_cons.mp h with rfl|t
        · exact lo
        · exact le y t
      · refine ⟨a,by simp,fun y h => ?_⟩
        rcases List.mem_cons.mp h with rfl|t
        · exact Nat.le_refl _
        · exact Nat.le_trans (le y t) (by omega)
    · exact ⟨a,by simp,fun y h => by
        rcases List.mem_cons.mp h with rfl|t
        · exact Nat.le_refl _
        · exact False.elim (some ⟨y,t⟩)⟩

theorem norm_zero (D : Nat) : norm (fun _ : Fin D => (0:Int))=0 := by
  simp [norm,sq,total_const]

private theorem close_scale (x y : Point D) (ne : dist x y≤4*w) :
    norm (times 8192 (diff x y)) ≤ radius w := by
  rw [norm_scale]
  change 8192^2*dist x y≤2^28*w
  omega

private theorem shell (hd : 0<D) (len : M=16384*D) (w : Nat) :
    ∃ A : Matrix M D, ∀ x : Point D, norm x≤radius w → radius w≤4*norm x → 0<norm x →
      power x A≤1024*M*norm x ∧
      M≤512*cnt (List.finRange M) (fun i => norm x≤128*amp x (A i)) := by
  obtain ⟨ys,size,small,cover⟩ := net D w
  obtain ⟨A,ok⟩ := choose_matrix ys size hd len
  obtain ⟨v,mem,max⟩ := max_on_list (ball D (radius w)) (fun z => power z A)
    ⟨fun _ => 0,mem_ball.mpr (by rw [norm_zero];omega)⟩
  have upper : power v A≤256*M*radius w := by
    obtain ⟨y,hy,ne⟩ := cover v (mem_ball.mp mem)
    have top := max _ (mem_ball.mpr (close_scale v y ne))
    rw [power_scale] at top
    have tr := power_triangle v y A
    have bound := Nat.le_trans (ok y hy).1 (Nat.mul_le_mul_left _ (small y hy))
    rw [Nat.mul_assoc] at bound ⊢
    omega
  refine ⟨A,?_⟩
  intro x smallX largeX pos
  constructor
  · apply Nat.le_trans (Nat.le_trans (max x (mem_ball.mpr smallX)) upper)
    have h := Nat.mul_le_mul_left M largeX
    grind only
  obtain ⟨y,hy,ne⟩ := cover x smallX
  have diffBound : 8192^2*power (diff x y) A≤256*M*radius w := by
    rw [← power_scale]; exact Nat.le_trans (max _ (mem_ball.mpr (close_scale x y ne))) upper
  have nx := norm_le x y
  have mx : 16*norm y≥radius w := by unfold radius at *; omega
  have py : 0<norm y := by omega
  have nGood := (ok y hy).2 py
  let X := List.finRange M
  let weak i := norm x≤128*amp x (A i)
  let lost i := radius w≤128*amp (diff x y) (A i)
  have combined : cnt X (active y A) ≤ cnt X weak+cnt X lost := by
    apply Nat.le_trans _ (cnt_or _ _ _)
    apply cnt_mono
    intro i _ h
    have tri : amp y (A i)≤2*amp x (A i)+2*amp (diff x y) (A i) := by
      have t := sqsub (dot x (A i)) (dot (diff x y) (A i))
      rw [dot_diff,show dot x (A i)-(dot x (A i)-dot y (A i))=dot y (A i) by omega] at t
      unfold amp; rw [dot_diff]; exact t
    unfold weak lost
    change norm y≤2*amp y (A i) at h
    omega
  have lose : radius w * cnt X lost ≤ 128 * power (diff x y) A := by
    have f := markov X lost (fun i => 128*amp (diff x y) (A i)) (B := radius w)
      (fun _ h => h)
    rw [total_mul] at f
    exact f
  have less : 512*cnt X lost ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.lt_of_lt_of_le pos smallX)
    grind only
  change 64*D<cnt X (active y A) at nGood
  change M≤512*cnt X weak
  omega

private theorem normalize (x : Point D) (pos : 0<norm x) (cap : norm x≤w) :
    ∃ j : Nat, 0<j ∧ norm (times j x)≤radius w ∧ radius w≤4*norm (times j x) := by
  have radius_le : w≤radius w := by unfold radius;omega
  suffices ∀ t : Nat, radius w≤4*t^2*norm x →
      ∃ j : Nat, 0<j ∧ norm (times j x)≤radius w ∧ radius w≤4*norm (times j x) from
    this (radius w) (by
      have h := Nat.le_mul_of_pos_right (radius w) (show 0<radius w by omega)
      have l := Nat.le_mul_of_pos_right (4*(radius w)^2) pos
      rw [← Nat.pow_two] at h;omega)
  intro t
  induction t with
  | zero => simp;omega
  | succ t ih =>
    intro hi
    by_cases enough : radius w≤4*t^2*norm x
    · exact ih enough
    · refine ⟨t+1,by omega,?_,by rw [norm_scale,← Nat.mul_assoc]; exact hi⟩
      rw [norm_scale]
      by_cases z : t=0
      · simpa [z] using Nat.le_trans cap radius_le
      have h := Nat.mul_le_mul_right (norm x) (Nat.pow_le_pow_left (by omega : t+1≤2*t) 2)
      rw [Nat.mul_pow,show (2:Nat)^2=4 by decide] at h; omega

/-- A uniform estimate for every direction up to the prescribed size. -/
theorem uniform (hd : 0<D) (len : M=16384*D) (w : Nat) :
    ∃ A : Matrix M D, ∀ x : Point D, 0<norm x → norm x≤w →
      power x A≤1024*M*norm x ∧
      M≤512*cnt (List.finRange M) (fun i => norm x≤128*amp x (A i)) := by
  obtain ⟨A,ok⟩ := shell hd len w
  refine ⟨A,?_⟩
  intro x hp hx
  obtain ⟨j,hj,hi,lo⟩ := normalize x hp hx
  have pos := Nat.pow_pos hj (n := 2)
  obtain ⟨u,v⟩ := ok _ hi lo (by rw [norm_scale]; exact Nat.mul_pos pos hp)
  rw [norm_scale,power_scale,Nat.mul_left_comm] at u
  refine ⟨Nat.le_of_mul_le_mul_left u pos, Nat.le_trans v (Nat.mul_le_mul_left _ (cnt_mono ?_))⟩
  intro i _ h
  unfold amp at h
  rw [norm_scale,dot_scale,sq_scale,Nat.mul_left_comm 128] at h
  exact Nat.le_of_mul_le_mul_left h pos

#print axioms uniform
end PathWeaverFormal.UniformProjection
