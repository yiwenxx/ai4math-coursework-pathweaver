import PathWeaverFormal.Alternating.Cascade

/-! Forward recursion at fixed dimension with a shorter alphabet of coordinates after each projection. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette

namespace Cascade
variable {k t i j : Nat}

def outer (k t i j : Nat) :=
  if i=0 then 0 else 6*k+6*i+3*t+121+2*ell k+15*j
def inner (k j : Nat) := 12*k+(40+3*ell k)*(j+1)
def Levels (k t i j : Nat) :=
  Palette (dim k) (reach k i) (trials k) (alphabet (outer k t i j)) (alphabet (inner k j))

theorem ended (hk : 0<k) (t j : Nat) : Levels k t 0 j := by
  refine Palette.relax (leaf _ _ _) (Nat.le_refl _) (Nat.two_pow_pos _) ?_
  have l : Cost (reach k 0) (7+ell k) :=
    narrow (short_nat hk (by simp only [widthBits,Nat.mul_zero,Nat.pow_zero];omega))
  have two : Cost 2 0 := Nat.le_refl _
  have u := (two.mul l).succ.pow (Nat.le_refl (dim k))
  exact (u.up (by unfold inner;rw [Nat.mul_succ];omega)).le

theorem descend (hk : 4≤k) (lo : ell k≤t) (hi : t≤k) (cap : i≤k) (pos : 0<i)
    (next : Levels k t (i-t) j) : Levels k t i (j+1) := by
  have p : 0<k := by omega
  have s : rows k t≤(2^(6*k-3*t))^2 := by
    rw [← Nat.pow_mul];exact pow2 (by omega)
  have sub : Palette (rows k t) (dim k*reach k i) (trials k) (alphabet (outer k t (i-t) j))
      (markCost (dim k) (widthBits k (i-t))*alphabet (inner k j)) :=
    change_base (length_eq hi) (next_fit p lo i) next
  refine Palette.relax (forward (valid hk lo hi cap) (Nat.two_pow_pos _) s sub) (Nat.le_refl _) ?_ ?_
  · have v : Cost (alphabet (outer k t (i-t) j)) (outer k t (i-t) j) := Nat.le_refl _
    have u := (primary p hi i).mul (v.pow (Nat.le_refl (2^(14+6*t))))
    apply Cost.le (u.up _)
    unfold outer
    rw [ite_eq_right (Nat.ne_of_gt pos)]
    split <;> omega
  · have v : Cost (alphabet (inner k j)) (inner k j) := Nat.le_refl _
    have w := (spectrum p (show i-t≤k by omega)).mul v
    apply Cost.le ((selected_price p (show t≤7*k by omega) w).up _)
    unfold inner
    rw [Nat.mul_succ (40+3*ell k) (j+1),Nat.mul_succ (40+3*ell k) j]
    omega

theorem chain (hk : 4≤k) (lo : ell k≤t) (hi : t≤k)
    (j i : Nat) (cap : i≤k) (fit : i≤j*t) : Levels k t i j := by
  induction j generalizing i with
  | zero =>
    rw [Nat.zero_mul] at fit
    rw [Nat.eq_zero_of_le_zero fit]
    exact ended (by omega) _ _
  | succ j ih =>
    rw [Nat.succ_mul] at fit
    by_cases h : i=0
    · rw [h];exact ended (by omega) _ _
    · exact descend hk lo hi cap (by omega) (ih _ (by omega) (by omega))

def charge (k t j : Nat) := 3*t+130+2*ell k+(40+3*ell k)*(j+1)

theorem initial (hk : 4≤k) (lo : ell k≤t) (hi : t≤k) (fit : k≤j*t) :
    Palette (dim k) (root k) (trials k) (alphabet (12*k+charge k t j))
      (alphabet (12*k+charge k t j)) := by
  refine Palette.relax (chain hk lo hi j k (Nat.le_refl _) fit) ?_ (costLE ?_) (costLE ?_)
  · have x := pow2 (by unfold widthBits;omega : 2^(6*k)+1≤widthBits k k)
    rw [Nat.pow_succ] at x
    have := Nat.two_pow_pos (2^(6*k))
    unfold root reach side;omega
  · unfold charge outer
    rw [Nat.mul_succ]
    have u := Nat.mul_le_mul_right j (show 15≤40+3*ell k by omega)
    split <;> omega
  · unfold charge inner;omega

end Cascade
end PathWeaverFormal.Alternating
