import PathWeaverFormal.Alternating.Batches.Bound

/-! Rounding the layer count and choosing the batch length. The radix
parameter T is the batch length times the bit length of k. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Cascade

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {i j a l T : Nat}

theorem more (hk : 16≤k) : 2*ell k≤k := by
  have u := (Nat.le_log2 (by omega : k≠0)).mpr (show 2^4≤k from hk)
  apply Nat.le_trans _ (Nat.log2_self_le (by omega : k≠0))
  unfold ell
  generalize k.log2=j at *
  obtain ⟨v,rfl⟩ := Nat.le.dest u
  induction v with
  | zero => decide
  | succ v ih =>
    rw [← Nat.add_assoc,Nat.pow_succ]
    omega

theorem root3 (hk : 16≤k) :
    ∃ j, 0<j ∧ j^3*ell k≤k ∧ k<(j+1)^3*ell k := by
  have u : k+1≤(k+1)^3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 1≤3)
  have top := Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
    (Nat.le_trans u (Nat.le_mul_of_pos_right _ (ell_pos k)))
  suffices ∀ i, k<(i+1)^3*ell k → ∃ j, 0<j ∧ j^3*ell k≤k ∧ k<(j+1)^3*ell k from this k top
  intro i
  induction i with
  | zero =>
    have := more hk
    simp;omega
  | succ i ih =>
    intro b
    by_cases e : (i+1)^3*ell k≤k
    · exact ⟨_,Nat.succ_pos _,e,b⟩
    exact ih (Nat.lt_of_not_ge e)

theorem select (hk : 16≤k) : ∃ t T, Plan k t T ∧ T^3≤8*k*(ell k)^2 := by
  obtain ⟨j,hj,lo,hi⟩ := root3 hk
  let t := j+1
  have u : t*ell k≤k := by
    by_cases e : j=1
    · rw [show t=2 by unfold t;omega];exact more hk
    have a : j+1≤j^2 := by
      rw [Nat.pow_two]
      have v := Nat.mul_le_mul_right j (by omega : 2≤j)
      omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans a
      (Nat.pow_le_pow_right hj (by decide : 2≤3)))) lo
  refine ⟨t,t*ell k,⟨by omega,Nat.succ_pos _,rfl,u,?_⟩,?_⟩
  · apply Nat.le_trans (Nat.le_of_lt hi)
    unfold t
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,Nat.le_refl]
  · have a := Nat.pow_le_pow_left (show t≤2*j by unfold t;omega) 3
    rw [Nat.mul_pow] at a
    rw [Nat.mul_pow,Nat.pow_succ (ell k) 2,Nat.mul_comm _ (ell k),←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    apply Nat.le_trans (Nat.mul_le_mul_right _ a)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ lo

namespace Plan
variable (p : Plan k t T)
include p

theorem depth : ∃ a, a≤t*t ∧ k≤a*T ∧ a*T≤k+T := by
  have h := p.enough
  rw [← Nat.mul_assoc] at h
  suffices ∀ j, k≤j*T → ∃ a, a≤j ∧ k≤a*T ∧ a*T≤k+T from this _ h
  intro j
  induction j with
  | zero => rw [Nat.zero_mul];exact fun e => ⟨0,by omega,by omega,by omega⟩
  | succ j ih =>
    intro u
    by_cases b : k≤j*T
    · obtain ⟨a,v,w⟩ := ih b
      exact ⟨a,by omega,w⟩
    exact ⟨j+1,Nat.le_refl _,u,by rw [Nat.succ_mul];omega⟩

theorem finish :
    Palette (dim k) (root k) (trials k) (alphabet (12*k+220*T)) (alphabet (12*k+220*T)) := by
  obtain ⟨a,lo,hi,c⟩ := p.depth
  have tk := p.short
  have cap := p.cap
  have pt := p.pt
  have pl := p.low
  obtain ⟨w,pw,cw,complete⟩ := p.collect lo (by omega)
  have few : 2*trials k≤2^path k := by
    rw [trials,← Nat.pow_succ']
    exact pow2 (by unfold path;have := p.pk;omega)
  have enough : 2*2^lossCharge T (a*T) t≤2^precision k := by
    rw [←Nat.pow_succ']
    exact pow2 (by unfold precision lossCharge;omega)
  have pair := complete.offer.finish (Nat.two_pow_pos _) enough pw
    (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) (by decide))) (Nat.two_pow_pos _) few
  refine pair.relax ?_ ?_ ?_
  · have b := pow2 (show 6*k≤6*(a*T) by omega)
    have f := pow2 (show 2^(6*k)+1≤bits T (a*T) by unfold bits;have := Nat.two_pow_pos (12*T);omega)
    rw [Nat.pow_succ] at f
    unfold radius root
    have := Nat.two_pow_pos (2^(6*k))
    omega
  · exact (((trials_cost p.pk).mul (name _)).up (by unfold outerCharge;omega)).le
  · have cost := (cw.mul (name (innerCharge k T t))).pow
      (mulPow p.trials_bound (short_nat p.pk (Nat.le_refl (path k))))
    exact (cost.up (by unfold innerCharge;omega)).le

end Plan
end
end Batches
end PathWeaverFormal.Alternating
