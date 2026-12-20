import PathWeaverFormal.Spread
import PathWeaverFormal.PaletteCost

/-!
Fully discrete proof of the thin-shell rate proposed in research log 32
of 555tery/quandle-orbit-series, issue 135. The lattice shell, isolated
buckets and sign projection arguments here do not use real analysis.
-/
namespace PathWeaverFormal.ThinShellGrowth
open PaletteCost Shell Spread

variable {N k : Nat}
def digits (k : Nat) := k^3*bits k
def blocks (k : Nat) := 16384*k*bits k
def capacity (k : Nat) := k^4*bits k
def trials (k : Nat) := 4*k^4*bits k
def scales (k : Nat) := 32*k
def path (k : Nat) := 16*bits k
def constant : Nat := 2^80

private theorem linear {x a : Nat} (p : 0<k) (h : Price k x a 0 1) :
    Price k x (2*a) 1 0 := by
  apply Nat.le_trans h.le
  apply Nat.pow_le_pow_right (by decide)
  have le : bits k≤2*k := by have := bits_le k;omega
  simpa [mono,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left a le

private theorem bits_cost (p : 0<k) : Price k (bits k) 2 0 1 :=
  ((base k).plus p).lower (bits_le k)
private theorem digits_cost (p : 0<k) : Price k (digits k) 10 1 0 :=
  linear p ((power k 3).mul (bits_cost p) p)
private theorem blocks_cost (p : 0<k) : Price k (blocks k) 34 1 0 :=
  linear p (((const k (by decide : 16384≤2^14)).mul (base k) p).mul (bits_cost p) p)
private theorem trials_cost (p : 0<k) : Price k (trials k) 8 0 1 :=
  ((const k (by decide : 4≤2^2)).mul (power k 4) p).mul (bits_cost p) p

private theorem shell_count (p : 0<k) :
    k^2*(digits k*(2^k+1)^2)<2^scales k := by
  have kk : Price k (k^2) 4 1 0 := linear p (power k 2)
  have pow := ((radix k).plus p).pow (show 2=mono k 2 0 0 by simp [mono])
  have all : Price k (k^2*(digits k*(2^k+1)^2)) 18 1 0 :=
    kk.mul ((digits_cost p).mul pow p) p
  apply Nat.lt_of_le_of_lt all.le
  exact Nat.pow_lt_pow_right (by decide) (by simp [mono,scales];omega)

private theorem table_count (p : 0<k) :
    2*trials k≤2^(3*blocks k) ∧ 2*(scales k*trials k)≤2^path k := by
  have small : Price k (2*trials k) 9 0 1 :=
    (const k (by decide : 2≤2^1)).mul (trials_cost p) p
  have big : Price k (2*(scales k*trials k)) 15 0 1 :=
    (const k (by decide : 2≤2^1)).mul
      (((const k (by decide : 32≤2^5)).mul (base k) p).mul (trials_cost p) p) p
  constructor
  · apply Nat.le_trans small.le
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.le_mul_of_pos_left (bits k) p
    simp only [mono,blocks,Nat.pow_zero,Nat.mul_one,Nat.pow_one,Nat.mul_assoc]
    omega
  · apply Nat.le_trans big.le
    exact Nat.pow_le_pow_right (by decide) (by simp [mono,path];omega)

private theorem tag_budget (p : 0<k) :
    Price k (8^(digits k)*(1+digits k*(2^k+1-1)^2)) 16 3 1 := by
  have whole : Price k (1+digits k*(2^k+1-1)^2) 13 1 0 := by
    rw [Nat.add_comm 1,Nat.add_sub_cancel]
    exact ((digits_cost p).mul ((radix k).pow (show 2=mono k 2 0 0 by simp [mono])) p).plus p
  exact ((const k (by decide : 8≤2^3)).pow
    (show digits k=mono k 1 3 1 by simp [digits,mono])).mul whole p

private theorem inner_budget (p : 0<k) :
    Price k ((blocks k*(2*(digits k*(2^k+1))+1)^(k^2))^(concentration*path k))
      (48*(2048*16)) 3 1 := by
  have symbol : Price k (2*(digits k*(2^k+1))+1) 14 1 0 :=
    ((const k (by decide : 2≤2^1)).mul ((digits_cost p).mul ((radix k).plus p) p) p).plus p
  have saved := (blocks_cost p).mul (symbol.pow (show k^2=mono k 1 2 0 by simp [mono])) p
  exact saved.pow (show concentration*path k=mono k (2048*16) 0 1 by
    simp only [concentration,path,mono,Nat.pow_zero,Nat.mul_one,Nat.pow_one,Nat.mul_assoc])

private def unitPrice : Nat := (6*concentration+1)*(1+18*contrast)
private theorem bucket_cost (k : Nat) :
    Price k (buckets concentration k contrast) unitPrice 1 0 := by
  unfold buckets Price q
  rw [← Nat.pow_succ',← Nat.pow_mul]
  simp only [mono,unitPrice,jump,Nat.pow_one,Nat.pow_zero,Nat.mul_one,Nat.mul_assoc]
  exact Nat.le_refl _

private theorem outer_budget (p : 0<k) :
    Price k ((cost (blocks k) concentration k contrast (trials k))^(scales k))
      ((32768+8+(3+unitPrice)*16384)*32) 3 1 := by
  have r : blocks k=mono k 16384 1 1 := by simp [blocks,mono]
  have heads := ((const k (by decide : 4≤2^2)).pow r).mul (trials_cost p) p
  have body := ((const k (by decide : 8≤2^3)).mul (bucket_cost k) p).pow r
  exact (heads.mul body p).pow (show scales k=mono k 32 1 0 by simp [scales,mono])

theorem budget (p : 0<k) :
    Price k (bound (2^k+1) (digits k) (blocks k) (k^2) concentration k contrast
      (trials k) (scales k) (digits k*(2^k+1)) (path k)) constant 3 1 := by
  have all := (tag_budget p).mul ((outer_budget p).mul (inner_budget p) p) p
  exact all.raise p (by decide) (by decide) (by decide)

/-- A k-bit radix, k³ · bits k digits, and an absolute bit budget. -/
theorem at_scale (large : 512≤k) (cap : N≤2^capacity k) :
    Jsp158.h N ≤ 2^(constant*k^3*bits k) := by
  have p : 0<k := by omega
  have bp : 0<bits k := Nat.succ_pos _
  have pos : 0<digits k := Nat.mul_pos (Nat.pow_pos p) bp
  have odd : (2^k+1)%2=1 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ];omega
  have len : blocks k*k^2=16384*digits k := by
    unfold blocks digits
    rw [show k^3=k*k^2 from Nat.pow_succ']
    ac_rfl
  have dim := Nat.pow_le_pow_left large 2
  have sq : 131072≤k^2 := Nat.le_trans (by decide : 131072≤512^2) dim
  have top : N≤(2^k+1)^digits k := by
    apply Nat.le_trans cap
    rw [show capacity k=k*digits k by
      unfold capacity digits;rw [show k^4=k*k^3 from Nat.pow_succ',Nat.mul_assoc],Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have tc : trials k=4*capacity k := Nat.mul_assoc _ _ _
  have cp : 0<capacity k := Nat.mul_pos (Nat.pow_pos p) bp
  have size : 4*N≤2^trials k := by
    apply Nat.le_trans (Nat.mul_le_mul_left 4 cap)
    rw [show 4=2^2 by decide,← Nat.pow_add,tc]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨room,few⟩ := table_count p
  have out := Spread.h_le odd top pos sq len p (Nat.le_refl _) (shell_count p)
    (by omega : 0<trials k) size room few
  apply Nat.le_trans out
  simpa only [mono,Nat.pow_one] using (budget p).le

private theorem bracket {x : Nat} (lo : capacity 512≤x) :
    ∃ j, 512≤j ∧ capacity j≤x ∧ x<capacity (j+1) := by
  have above : x<capacity (512+x) := by
    have a : 0<512+x := by omega
    have b : 512+x≤(512+x)^4 := by simpa using Nat.pow_le_pow_right a (by decide : 1≤4)
    exact Nat.lt_of_lt_of_le (by omega : x<(512+x)^4)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  suffices ∀ y, x<capacity (512+y) →
      ∃ j, 512≤j ∧ capacity j≤x ∧ x<capacity (j+1) from this x above
  intro y
  induction y with
  | zero => simp;omega
  | succ y ih =>
    intro high
    by_cases h : capacity (512+y) ≤ x
    · exact ⟨512+y,by omega,h,high⟩
    · exact ih (by omega)

private theorem log_le {x a : Nat} (bound : x≤2^a) : x.log2≤a := by
  by_cases h : x=0
  · simp [h]
  exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) bad)
    (Nat.le_trans (Nat.log2_self_le h) bound)

theorem logarithmic (large : capacity 512≤N.log2) :
    (Jsp158.h N).log2^4 ≤ (16*constant)^4*N.log2^3*(N.log2.log2+1) := by
  obtain ⟨j,hj,lo,hi⟩ := bracket large
  have p : 0<j := by omega
  have cap := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := N)))
    (Nat.pow_le_pow_right (by decide : 0<2) hi)
  have main := log_le (at_scale (by omega : 512≤j+1) cap)
  have jle : j≤N.log2 := Nat.le_trans (Nat.le_trans
    (by simpa using Nat.pow_le_pow_right p (by decide : 1≤4) : j≤j^4)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos j.log2))) lo
  have near : bits (j+1)≤2*bits j := by
    have r : (j+1).log2≤j.log2+1 := log_le Nat.lt_log2_self
    unfold bits;omega
  have cost : (Jsp158.h N).log2 ≤ (16*constant)*(j^3*bits j) := by
    apply Nat.le_trans main
    have pow := Nat.pow_le_pow_left (by omega : j+1≤2*j) 3
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ pow) near)
    rw [Nat.mul_pow]
    exact Nat.le_of_eq (by rw [show 16=2^3*2 by decide];ac_rfl)
  have log : bits j ≤ N.log2.log2+1 := by
    have le := Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt p)) jle
    have h : j.log2≤N.log2.log2 := Nat.le_of_not_gt fun bad =>
      Nat.not_le_of_lt (Nat.lt_log2_self (n := N.log2))
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) bad) le)
    exact Nat.succ_le_succ h
  apply Nat.le_trans (Nat.pow_le_pow_left cost 4)
  rw [Nat.mul_pow,show (j^3*bits j)^4=capacity j^3*bits j by
    unfold capacity
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.pow_succ (bits j) 3,Nat.mul_assoc]]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)) log

#print axioms at_scale
#print axioms logarithmic
end PathWeaverFormal.ThinShellGrowth
