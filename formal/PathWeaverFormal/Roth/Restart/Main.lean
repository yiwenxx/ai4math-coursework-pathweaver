import PathWeaverFormal.Roth.Restart.Iteration
import PathWeaverFormal.Roth.Embed

/-!
A bound for all three-progression-free subsets of an interval, and its
application to the original coloring problem. All logarithms are floored.
-/
namespace PathWeaverFormal.Roth.Restart
open FractionalConflict FiniteTables Jsp158
set_option exponentiation.threshold 512
variable {M N L b : Nat} {A : Nat → Prop}

theorem volume_with {cost extra vol : Nat}
    (method : ∀ {n : Nat} [NeZero n] {r : Primitive n}, Method r b cost extra)
    (last : Terminal b cost extra vol) (room : cost≤charge b)
    (p : 0<M) (free : ThreeFree M A) (hb : 8≤b)
    (size : 12*M≤2^(base b^2)*cnt (List.range M) A) : M≤2^vol := by
  obtain ⟨k,h,v⟩ := modulus p
  let n := 3^(k+1)
  haveI : NeZero n := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3))⟩
  have big : 2<n := by unfold n;omega
  obtain ⟨w,half⟩ := half_exists (third_odd (k+1)) big
  have nz : 0<cnt (List.range M) A := by
    apply Classical.byContradiction
    intro no
    rw [show cnt (List.range M) A=0 by omega,Nat.mul_zero] at size
    omega
  obtain ⟨X,c,fx⟩ := embed free h nz
  obtain ⟨r⟩ := Primitive.exists_root k
  exact iterate_with r method last room half hb (by omega) fx (by rw [c];omega)

theorem volume (p : 0<M) (free : ThreeFree M A) (hb : 8≤b)
    (size : 12*M≤2^(base b^2)*cnt (List.range M) A) : M≤2^volumeCost b :=
  volume_with old_method (fun l h s => terminal hb l h s) (Nat.le_refl _) p free hb size

theorem bracket (x : Nat) (p : 1≤x) :
    ∃ b, 8≤b ∧ b≤x.log2+8 ∧ x≤base b^2 ∧ base b^2≤2^512*x := by
  let b := max 8 (x.log2/64+1)
  refine ⟨b,Nat.le_max_left _ _,by unfold b;omega,?_,?_⟩
  · rw [base,← Nat.pow_mul]
    apply Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := x)))
    exact Nat.pow_le_pow_right (by decide) (by unfold b;omega)
  · rw [base,← Nat.pow_mul]
    have le := Nat.mul_le_mul_left (2^512) (Nat.log2_self_le (by omega : x≠0))
    rw [← Nat.pow_add] at le
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold b;omega)) le

def bound : Nat := 2^460*(2^512)^5
def estimate (L : Nat) := bound*(L.log2+8)*L^5+1


/-- Eight times the largest j with 65536 j² ≤ log₂ L. -/
noncomputable def saving (L : Nat) := 8*stopAt (L.log2/64)
def sharp (x L : Nat) : Prop := x * 2^saving L ≤ 2*bound*L^5

theorem saving_lo (L : Nat) : L.log2<1024*((saving L+8)*(saving L+8)) := by
  have a := stop_gt (L.log2/64)
  unfold saving
  rw [show ∀ x : Nat, (8*x+8)*(8*x+8)=64*((x+1)*(x+1)) by intro x;grind only]
  omega

theorem saving_hi (L : Nat) : 1024*(saving L*saving L)≤L.log2 := by
  unfold saving
  rw [show ∀ x : Nat, 8*x*(8*x)=64*(x*x) by intro x;grind only]
  have := stop_sq (L.log2/64)
  omega

private theorem derive (p : 0<M) (free : ThreeFree M A) (l : 1≤L)
    (den : 12*M≤2^L*cnt (List.range M) A) (npos : 0<N) (nm : N≤M*2) :
    sharp N.log2 L := by
  obtain ⟨b,hb,_,size,small⟩ := bracket L l
  have start := Nat.le_trans den (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size))
  have top := volume p free hb start
  have num : N≤2^(volumeCost b+1) := by
    rw [Nat.pow_succ]
    exact Nat.le_trans nm (Nat.mul_le_mul_right 2 top)
  have log : N.log2 ≤ volumeCost b+1 := Nat.le_of_not_gt fun h => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) h)
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt npos)) num)

  have b0 : L.log2/64≤b := by
    rw [base,← Nat.pow_mul] at size
    have v : L.log2 ≤ 32*b*2 := by
      apply Nat.le_of_not_gt
      intro h
      exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) h)
        (Nat.le_trans (Nat.log2_self_le (by omega : L≠0)) size)
    omega
  have s : saving L≤8*stopAt b := Nat.mul_le_mul_left _ (stop_of (Nat.le_trans (stop_sq _) b0))
  have v : N.log2 ≤ 2*volumeCost b := by
    have t : 0<volumeCost b := Nat.two_pow_pos _
    omega
  have a : volumeCost b * 2^saving L ≤ 2^460*(base b^2)^5 := by
    simp only [volumeCost,base,← Nat.pow_mul,← Nat.pow_add]
    have := stop_le b
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold sharp
  apply Nat.le_trans (Nat.mul_le_mul_right _ v)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 a)
  have t := Nat.pow_le_pow_left small 5
  rw [Nat.mul_pow] at t
  apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ t))
  exact Nat.le_of_eq (by unfold bound;ac_rfl)

theorem sharp.weaken {x : Nat} (s : sharp x L) : x≤estimate L := by
  have l := Nat.le_trans (Nat.le_mul_of_pos_right x (Nat.two_pow_pos _)) s
  rw [Nat.mul_comm 2] at l
  have := Nat.mul_le_mul_right (L^5) (Nat.mul_le_mul_left bound (by omega : 2≤L.log2+8))
  unfold estimate;omega

theorem quantitative (p : 0<M) (free : ThreeFree M A) (l : 1≤L)
    (den : 12*M≤2^L*cnt (List.range M) A) : M.log2≤estimate L :=
  (derive p free l den p (by omega)).weaken

/-- Pass an interval estimate to a free subset or a coloring without repeating the rounding. -/
def IntervalBound (R : Nat → Nat → Prop) :=
  ∀ {M N L : Nat} {A : Nat → Prop}, 0<M → ThreeFree M A → 1≤L →
    12*M≤2^L*cnt (List.range M) A → 0<N → N≤M*2 → R N.log2 L

theorem from_subset {R : Nat → Nat → Prop} (estimateR : IntervalBound R) (free : ThreeFree M A) (nonempty : 0<cnt (List.range M) A) :
    R M.log2 (M.log2+5-(cnt (List.range M) A).log2) := by
  let t := cnt (List.range M) A
  have u : t≤M := by simpa using cnt_le (List.range M) A
  have p := Nat.log2_self_le (Nat.ne_of_gt nonempty)
  have l : t.log2≤M.log2 := Nat.le_of_not_gt fun h => Nat.not_le_of_lt
    (Nat.lt_log2_self (n:=M)) (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.le_trans p u))
  have h : 1≤M.log2+5-t.log2 := by omega
  have pm := Nat.lt_of_lt_of_le nonempty u
  apply estimateR pm free h _ pm (by omega)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ p)
  rw [← Nat.pow_add,show M.log2+5-t.log2+t.log2=M.log2+5 by omega,
    show M.log2+5=M.log2+1+4 by omega,Nat.pow_add _ _ 4]
  have := Nat.lt_log2_self (n:=M)
  omega

theorem from_coloring {R : Nat → Nat → Prop} (estimateR : IntervalBound R) (pos : 0<N) : R N.log2 ((h N).log2+5) := by
  let M := prefixLength N
  have pm : 0<M := by unfold M prefixLength;omega
  have le : M ≤ h N*r3 M := FractionalConflict.lower N
  obtain ⟨A,free,eq⟩ := (r3_spec M).1
  apply estimateR pm free (by omega) _ pos (by unfold M prefixLength;omega)
  rw [eq]
  have up : 16*h N ≤ 2^((h N).log2+5) := by
    apply Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.le_of_lt Nat.lt_log2_self))
    rw [show (16:Nat)=2^4 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ up)
  rw [Nat.mul_assoc]
  omega

theorem three_free_sharp (free : ThreeFree M A) (nonempty : 0<cnt (List.range M) A) :
    sharp M.log2 (M.log2+5-(cnt (List.range M) A).log2) :=
  from_subset (R:=sharp) derive free nonempty

theorem lower_sharp (pos : 0<N) : sharp N.log2 ((h N).log2+5) :=
  from_coloring (R:=sharp) derive pos

theorem three_free (free : ThreeFree M A) (nonempty : 0<cnt (List.range M) A) :
    M.log2≤estimate (M.log2+5-(cnt (List.range M) A).log2) :=
  (three_free_sharp free nonempty).weaken

theorem lower (pos : 0<N) : N.log2≤estimate ((h N).log2+5) :=
  (lower_sharp pos).weaken

#print axioms three_free_sharp
#print axioms lower_sharp
#print axioms three_free
#print axioms lower
end PathWeaverFormal.Roth.Restart
