import PathWeaverFormal.Alternating.Chain
import PathWeaverFormal.Alternating.RouteStep

/-! Defect and alphabet budgets when all nodes share an outer table identifier. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Spread Cascade

namespace Routes
variable {α β : Type} {m n d s g u U V w Q R t k B H D : Nat}

variable {i j : Nat}

def precision (k : Nat) := 256*k
def rarity (k : Nat) := 128*k
def defect (k t j : Nat) := 2^((15+6*t)*j+6*k+8+ell k)
def innerBits (k j : Nat) := 12*k+20+ell k+j

def Tree (k t i j : Nat) :=
  Offers (dim k) (reach k i) (trials k) (alphabet (outer k t i j))
    (alphabet (innerBits k j)) ((blocks t)^j) (concentration^j)
    (2^precision k) (defect k t j)

theorem copies (hk : 0<k) : repeatCount (precision k)≤2^(11+ell k) := by
  exact Nat.le_trans (by unfold repeatCount precision;omega) (times (by decide : 2048≤2^11) k)

theorem room (hk : 0<k) :
    4*2^(precision k)*repeatCount (precision k)≤q (rarity k) := by
  apply Nat.le_trans (mulPow (mulPow (show 4≤2^2 by decide) (Nat.le_refl _)) (copies hk))
  unfold q precision rarity
  rw [← Nat.pow_succ']
  have := ell_le hk
  exact pow2 (by omega)

theorem bucket_bound (hk : 0<k) (a : Nat) :
    Cost (buckets (rarity k) (2^a) spreadFactor) (a+60+ell k) := by
  unfold buckets q rarity
  rw [← Nat.pow_succ']
  have pre := narrow (Nat.le_trans (show 6*(128*k)+1≤1024*k by omega)
    (times (by decide : 1024≤2^10) k))
  exact (pre.pow (mulPow (show 1+18*spreadFactor≤2^47 by decide) (Nat.le_refl (2^a)))).up
    (by omega)

theorem primary_bound (hk : 0<k) (ht : t≤k) (i : Nat) :
    Cost (primaryCost (precision k) (rarity k) (2^(6*k-3*t)) (blocks t) (levels k i))
      (6*k+6*i+3*t+120+2*ell k) := by
  have b := (tiny (by decide : 8≤2^3)).mul (bucket_bound hk (6*k-3*t))
  have c := (tiny (copies hk)).mul b
  exact (c.pow (mulPow (Nat.le_refl (2^(6*i+8+ell k))) (Nat.le_refl (2^(14+6*t))))).up
    (by omega)

theorem defect_bound (hi : i≤k) (t j : Nat) :
    levels k i*blocks t+blocks t*defect k t j≤defect k t (j+1) := by
  have a : levels k i≤defect k t j := pow2 (by omega)
  have h := Nat.mul_le_mul_left (blocks t) a
  rw [Nat.mul_comm (levels k i)]
  apply Nat.le_trans (Nat.add_le_add_right h _)
  rw [← Nat.two_mul,blocks,defect,defect,← Nat.pow_add,← Nat.pow_succ',Nat.mul_succ]
  exact pow2 (by omega)

theorem done (hk : 0<k) (t j : Nat) : Tree k t 0 j := by
  refine Offers.relax (terminal _ _ _ _ _ _ (Nat.pow_pos (by decide : 0<concentration)))
    (Nat.le_refl _) (Nat.two_pow_pos _) ?_ (Nat.le_refl _)
  have l : Cost (reach k 0) (7+ell k) :=
    narrow (short_nat hk (by simp only [widthBits,Nat.mul_zero,Nat.pow_zero];omega))
  have two : Cost 2 0 := Nat.le_refl _
  have u := (two.mul l).succ.pow (Nat.le_refl (dim k))
  exact (u.up (by unfold innerBits;omega)).le

theorem grow (hk : 4≤k) (lo : ell k≤t) (hi : t≤k) (cap : i≤k) (pos : 0<i)
    (next : Tree k t (i-t) j) : Tree k t i (j+1) := by
  have p : 0<k := by omega
  have row : Cascade.rows k t≤(2^(6*k-3*t))^2 := by
    rw [← Nat.pow_mul];exact pow2 (by omega)
  have sub := Offers.change_base (length_eq hi) (next_fit p lo i) next
  unfold Tree
  rw [Nat.pow_succ',Nat.pow_succ']
  refine Offers.relax (descend (valid hk lo hi cap) (show 0<rarity k by unfold rarity;omega)
    (Nat.two_pow_pos _) row (room p) sub) (Nat.le_refl _) ?_ ?_ (defect_bound cap _ _)
  · have v : Cost (alphabet (outer k t (i-t) j)) (outer k t (i-t) j) := Nat.le_refl _
    have u := (primary_bound p hi i).mul (v.pow (Nat.le_refl (2^(14+6*t))))
    apply Cost.le (u.up _)
    unfold outer
    rw [ite_eq_right (Nat.ne_of_gt pos)]
    split <;> omega
  · have v : Cost (alphabet (innerBits k j)) (innerBits k j) := Nat.le_refl _
    have u := (spectrum p (show i-t≤k by omega)).mul v
    exact (u.up (by unfold innerBits;omega)).le

theorem tree (hk : 4≤k) (lo : ell k≤t) (hi : t≤k)
    (j i : Nat) (cap : i≤k) (fit : i≤j*t) : Tree k t i j := by
  induction j generalizing i with
  | zero =>
    rw [Nat.zero_mul] at fit
    rw [Nat.eq_zero_of_le_zero fit]
    exact done (by omega) _ _
  | succ j ih =>
    rw [Nat.succ_mul] at fit
    by_cases h : i=0
    · rw [h];exact done (by omega) _ _
    · exact grow hk lo hi cap (by omega) (ih _ (by omega) (by omega))

end Routes
end PathWeaverFormal.Alternating

