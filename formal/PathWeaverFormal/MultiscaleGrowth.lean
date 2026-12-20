import PathWeaverFormal.Multiscale
import PathWeaverFormal.PaletteCost

/-!
An integer bound with a power saving in the logarithm. The capacity is
2^(k^15). The bit budget is O(k^14 (1+log₂ k)^3).
-/
namespace PathWeaverFormal.MultiscaleGrowth
open GridSelection FiniteTables PaletteCost Multiscale CoarseEnergy

variable {k N : Nat}

def depth (k : Nat) := mono k 16 0 1
def probes (k : Nat) := mono k 32768 10 1
def saved (k : Nat) := 2*(2*(depth k*probes k))
def attempts (k : Nat) := mono k 16 12 1
def gain (k : Nat) := 2^mono k 16 6 1

private theorem km (k a : Nat) : k^a=mono k 1 a 0 := by simp [mono]
private theorem k1 (k : Nat) : k=mono k 1 1 0 := by simp [mono]

private theorem level_eq (k : Nat) : levels (k^2) k = 256*k^4 := by
  unfold levels
  rw [Nat.mul_pow,Nat.mul_comm (k^2) (16^2),Nat.mul_left_comm,← Nat.pow_add]

private theorem level_cost (p : 0<k) : Price k (levels (k^2) k+1) 13 0 1 := by
  rw [level_eq]
  exact ((const k (by decide : 256≤2^8)).mul (power k 4) p).plus p

private theorem alpha_cost (p : 0<k) : Price k (alphabet (k^2) k) 8 0 1 :=
  ((base k).mul (const k (by decide : 16≤2^4)) p).mul
    ((const k (by decide : 2≤2^1)).mul (power k 2) p) p

private theorem overhead (p : 0<k) :
    gain k*buckets (k^6)*4*attempts k ≤ 2^mono k 128 6 1 := by
  have bh : Price k (buckets (k^6)) 26 6 1 := by
    unfold buckets
    rw [← Nat.pow_add]
    apply ((power k 12).plus p).pow_le (d := 2) (e := 6) (f := 0)
    have := Nat.pow_pos p (n := 6)
    simp [mono]; omega
  have unit : Price k (bits k) 2 0 1 := ((base k).plus p).lower (bits_le k)
  have tryCost : Price k (attempts k) 18 0 1 := by
    have h := ((const k (by decide : 16≤2^4)).mul (power k 12) p).mul unit p
    change Price k (16*k^12*bits k) 18 0 1 at h
    have eq : attempts k=16*k^12*bits k := by simp [attempts,mono]
    rw [eq]
    exact h
  have g : Price k (gain k) 16 6 1 := Nat.le_refl _
  have total : Price k (gain k*buckets (k^6)*4*attempts k) 62 6 1 :=
    (((g.mul bh p).mul (const k (by decide : 4≤2^2)) p).mul tryCost p)
  exact (total.raise p (by decide : 62≤128) (Nat.le_refl _) (Nat.le_refl _)).le

private theorem params (p : 0<k) :
    Scales (k^12*levels (k^2) k) (k^12) (probes k) (k^6) (attempts k) (gain k)
      ((levels (k^2) k+1)^(k^12)) := by
  have pk := Nat.pow_pos p (n := 12)
  have dpos : 0<attempts k := Nat.mul_pos (Nat.mul_pos (by decide) pk) (Nat.pow_pos (Nat.succ_pos _))
  have count : Price k ((levels (k^2) k+1)^(k^12)) 13 12 1 :=
    (level_cost p).pow (km k 12)
  have few : 2*(levels (k^2) k+1)^(k^12) ≤ 2^attempts k :=
    (((const k (by decide : 2≤2^1)).mul count p).raise p
      (by decide : 1+13≤16) (Nat.le_refl _) (Nat.le_refl _)).le
  refine ⟨pk,dpos,few,?_,?_⟩
  · have eq : (gain k)^(k^6)=2^attempts k := by
      unfold gain attempts
      rw [← Nat.pow_mul,km k 6,mono_mul]
    rw [eq]
    have : 0<(levels (k^2) k+1)^(k^12) := Nat.pow_pos (Nat.succ_pos _)
    omega
  · intro b hb
    have level : levels (k^2) k=mono k 256 4 0 := by simp [mono,level_eq]
    have pos : 0<levels (k^2) k := by rw [level_eq]; exact Nat.mul_pos (by decide) (Nat.pow_pos p)
    have half' := half pos (by rw [Nat.mul_comm (levels (k^2) k)]; exact hb : b+k^12≤levels (k^2) k*k^12)
    have amp := Nat.pow_le_pow_left half' (mono k 128 6 1)
    have eq : levels (k^2) k*mono k 128 6 1=probes k := by
      unfold probes
      rw [level,mono_mul]
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,eq] at amp
    apply Nat.le_trans _ amp
    apply Nat.mul_le_mul_right
    exact overhead p

theorem selector (p : 0<k) :
    ∃ T : (Fin (k^12) → Fin (levels (k^2) k+1)) → Fin (saved k) → Fin (k^12),
      Tolerant T (k^12) := by
  have cap : levels (k^2) k<2^depth k := by
    apply Nat.lt_of_succ_le
    exact ((level_cost p).raise p (by decide : 13≤16) (Nat.le_refl _) (Nat.le_refl _)).le
  have bound := Nat.mul_lt_mul_of_pos_right cap (Nat.pow_pos p (n := 12))
  rw [Nat.mul_comm (levels (k^2) k)] at bound
  exact tolerantGrid (Nat.pow_pos p) (params p) bound

private theorem saved_eq (k : Nat) : saved k=mono k 2097152 10 2 := by
  have two : 2=mono k 2 0 0 := by simp [mono]
  unfold saved depth probes
  rw [two,mono_mul,mono_mul,mono_mul,← two]

private theorem row_cost (p : 0<k) :
    Price k (CoarseEnergy.cost (k^12) (k^2) k (saved k)) 16777229 12 3 := by
  have energies := (level_cost p).pow (km k 12)
  have records := ((alpha_cost p).pow (km k 2)).pow (saved_eq k)
  exact energies.mul records p

private theorem bin_cost (p : 0<k) :
    Price k (ResidueBins.cost (k^14) k (3*k^13) (k^13)) 66 13 1 := by
  have size : 3*k^13+k^13=mono k 4 13 0 := by simp [mono]; omega
  have bins := (power k 14).mul (const k (by decide : 3≤2^2)) p
  exact (base k).mul ((bins.pow size).plus p) p

def constant := 2^25

theorem price (p : 0<k) :
    Price k (budget (2^k+1) (k^12) (k^2) k k (3*k^13) (k^13) (saved k))
      constant 14 3 := by
  have labels := ((bin_cost p).mul ((row_cost p).pow (k1 k)) p).pow (k1 k)
  have r : 3*k^13=mono k 3 13 0 := by simp [mono]
  have raw := (((power k 14).mul ((radix k).plus p) p).pow r).plus p
  have tags := (const k (by decide : 8≤2^3)).pow (km k 14)
  have whole : Price k (1+k^14*(2^k+1-1)^2) 17 1 1 := by
    rw [Nat.add_sub_cancel,Nat.add_comm 1]
    exact ((power k 14).mul ((radix k).pow (show 2=mono k 2 0 0 by simp [mono])) p).plus p
  have full : Price k _ 16777364 14 3 := (tags.mul whole p).mul (raw.mul labels p) p
  unfold budget
  rw [show k^12*k^2=k^14 from (Nat.pow_add k 12 2).symm]
  exact full.raise p (by decide) (by decide) (by decide)

/-- Capacity 2^(k^15) with no rounding or selector hypotheses. -/
theorem at_scale (p : 0<k) (cap : N≤2^(k^15)) :
    Jsp158.h N ≤ 2^(constant*k^14*(k.log2+1)^3) := by
  have pos : 0<k^12 := Nat.pow_pos p
  have odd : (2^k+1)%2=1 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; omega
  have size : N≤(2^k+1)^(k^12*k^2) := by
    apply Nat.le_trans cap
    rw [← Nat.pow_add,show k^15=k*k^14 from Nat.pow_succ',Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have room : k^12*k^2<k*(k^13+1) := by
    rw [← Nat.pow_add,Nat.mul_succ,← Nat.pow_succ']
    change k^14<k^14+k
    omega
  have many : k*(k^12+2*k^12)≤3*k^13 := by
    rw [Nat.mul_add,Nat.mul_left_comm k 2,← Nat.pow_succ']
    change k^13+2*k^13≤3*k^13
    omega
  obtain ⟨T,sel⟩ := selector p
  exact Nat.le_trans (Multiscale.h_le odd pos (Nat.pow_pos p) p size (Nat.le_refl _) room many sel)
    (price p).le



private theorem bracket (x : Nat) (pos : 0<x) :
    ∃ j, 0<j ∧ j^15≤x ∧ x<(j+1)^15 := by
  suffices ∀ y : Nat, x<(y+1)^15 → ∃ j, 0<j ∧ j^15≤x ∧ x<(j+1)^15 from
    this x (by change x+1≤(x+1)^15; simpa using (Nat.pow_le_pow_right (Nat.succ_pos x) (by decide : 1≤15)))
  intro y
  induction y with
  | zero => simp; omega
  | succ y ih =>
    intro hi
    by_cases low : (y+1)^15≤x
    · exact ⟨y+1,by omega,low,hi⟩
    · exact ih (by omega)

private theorem log_le {x a : Nat} (bound : x≤2^a) : x.log2≤a := by
  by_cases h : x=0
  · simp [h]
  exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) bad)
    (Nat.le_trans (Nat.log2_self_le h) bound)

theorem logarithmic (large : 2≤N) :
    (Jsp158.h N).log2^15 ≤
    (constant*2^14)^15 * N.log2^14 * (N.log2.log2+2)^45 := by
  have lp : 0<N.log2 := by
    have h := Nat.lt_log2_self (n := N)
    by_cases z : N.log2=0
    · rw [z] at h; omega
    · omega
  obtain ⟨j,p,low,hi⟩ := bracket _ lp
  have cap := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := N)))
    (Nat.pow_le_pow_right (by decide : 0<2) hi)
  have small := log_le (at_scale (Nat.succ_pos _) cap)
  have jl : j≤N.log2 := Nat.le_trans (by simpa using
    (Nat.pow_le_pow_right p (by decide : 1≤15))) low
  have log : (j+1).log2≤N.log2.log2+1 :=
    log_le (Nat.le_trans (Nat.succ_le_succ jl) Nat.lt_log2_self)
  have upper : (Jsp158.h N).log2 ≤ constant*2^14*j^14*(N.log2.log2+2)^3 := by
    apply Nat.le_trans small
    apply Nat.mul_le_mul
    · rw [Nat.mul_assoc constant (2^14),← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · exact Nat.pow_le_pow_left (Nat.succ_le_succ log) _
  apply Nat.le_trans (Nat.pow_le_pow_left upper 15)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  rw [show 14*15=15*14 by decide,Nat.pow_mul j 15]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))

#print axioms at_scale
#print axioms logarithmic
end PathWeaverFormal.MultiscaleGrowth
