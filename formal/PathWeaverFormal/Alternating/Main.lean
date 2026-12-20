import PathWeaverFormal.Alternating.Schedule

/-! The alternating shell bound in terms of N, with floor binary logarithms. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette MirrorDigitTransfer

variable {k N : Nat}

def capacity (k : Nat) := 2^(60*k)
def overhead (N : Nat) := 130000+700*(N.log2.log2.log2+2)^2

private theorem radix_le (k : Nat) : radix k≤limit k (42*k) := by
  unfold radix limit
  rw [Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.pow_succ]
  have := Nat.two_pow_pos (2^(18*k));omega

private theorem digit_tags (hk : 2≤k) :
    Cost (8^(2^(42*k))*(1+2^(42*k)*(radix k-1)^2)) (42*k+4) := by
  have h := (tiny (by decide : 8≤2^3)).pow (Nat.le_refl (2^(42*k)))
  have d := dimension_cost (k:=k) (by omega) (Nat.le_refl (42*k))
  have p : Cost (radix k-1) (18*k) := by unfold radix;rw [Nat.add_sub_cancel];exact Nat.le_refl _
  have z := (d.mul (p.pow (by decide : 2≤2^1))).succ
  rw [Nat.add_comm 1]
  have := ell_le (k:=k) (by omega)
  exact (h.mul z).up (by omega)

theorem at_scale (hk : 2≤k) (cap : N≤2^capacity k) :
    Jsp158.h N ≤ alphabet (42*k+excess k+2) := by
  have base : 0<2^(18*k) := Nat.two_pow_pos _
  have odd : radix k%2=1 := by
    unfold radix
    generalize 2^(18*k)=j at *
    cases j with
    | zero => omega
    | succ j => rw [Nat.pow_succ];omega
  have size : 4*N≤2^trials k := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
    rw [show 4=2^2 by decide,← Nat.pow_add,trials,Nat.pow_add 2 (60*k)]
    unfold capacity
    have := Nat.two_pow_pos (60*k)
    exact pow2 (by omega)
  have fit : N≤(radix k)^(2^(42*k)) := by
    apply Nat.le_trans cap
    rw [capacity,show 60*k=18*k+42*k by omega,Nat.pow_add,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have pal : Palette (2^(42*k)) (radix k) (trials k) (alphabet (42*k+excess k))
      (alphabet (42*k+excess k)) :=
    Palette.relax (start hk) (radix_le k) (Nat.le_refl _) (Nat.le_refl _)
  apply Nat.le_trans (Palette.h_le pal odd fit size)
  have p : Cost (alphabet (42*k+excess k)) (42*k+excess k) := Nat.le_refl _
  exact (((digit_tags hk).mul (p.mul p)).up (by unfold excess;omega)).le

private theorem log_le {x a : Nat} (h : x≤2^a) : x.log2≤a := by
  by_cases z : x=0
  · simp [z]
  exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) bad)
    (Nat.le_trans (Nat.log2_self_le z) h)

private theorem excess_le {q : Nat} (h : ell k ≤ q+2) :
    420+10*(excess k+2)≤130000+700*(q+2)^2 := by
  have e : excess k = 12580+66*ell k+4*(ell k)^2 := by
    unfold excess tax;rw [Nat.pow_two];grind only
  have le := Nat.pow_le_pow_left h 2
  have b : q+2≤(q+2)^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  rw [e];omega

theorem logarithmic (large : 60≤N.log2.log2) :
    (Jsp158.h N).log2^10 ≤ N.log2^7 * 2^(overhead N) := by
  let q := N.log2.log2
  let t := q/60+1
  have hk : 2≤t := by unfold t q;omega
  have lo : 60*t≤q+60 := by unfold t;omega
  have hi : q+1≤60*t := by unfold t;omega
  have cap : N≤2^capacity t := by
    have b := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=N.log2)) (pow2 hi)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (pow2 b)
  have price := log_le (at_scale hk cap)
  have qle : ell t≤q.log2+2 := by
    have tc : t≤2^(q.log2+1) := Nat.le_trans (by unfold t;omega : t≤q+1) Nat.lt_log2_self
    have := log_le tc;unfold ell;omega
  have bound : 420+10*(excess t+2)≤overhead N := excess_le qle
  have pos : N.log2≠0 := by intro z;rw [z] at large;contradiction
  apply Nat.le_trans (Nat.pow_le_pow_left price 10)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le pos) 7))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  apply pow2
  change (42*t+excess t+2)*10≤q*7+overhead N
  omega

#print axioms at_scale
#print axioms logarithmic
end PathWeaverFormal.Alternating
