import PathWeaverFormal.Alternating.CascadeMain
import PathWeaverFormal.Alternating.Tree

/-! The two-thirds upper estimate with a square-root error in log log N. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Spread Cascade

namespace Routes
variable {α β : Type} {m n d s g u U V w Q R t k B H D : Nat}

variable {j N : Nat}

def extra (k t j : Nat) := 3*t+130+2*ell k+15*j

theorem make (hk : 4≤k) (lo : ell k≤t) (hi : t≤k) (fit : k≤j*t)
    (hj : j≤2*k) (small : j*t≤8*k) :
    Palette (dim k) (root k) (trials k) (alphabet (12*k+extra k t j))
      (alphabet (12*k+extra k t j)) := by
  have p : 0<k := by omega
  have u := ell_le p
  have enough : 2*defect k t j≤2^precision k := by
    rw [defect,← Nat.pow_succ',Nat.add_mul,Nat.mul_assoc 6,Nat.mul_comm t j]
    exact pow2 (by unfold precision;omega)
  have few : 2*trials k≤2^path k := by
    rw [trials,← Nat.pow_succ']
    exact pow2 (by unfold path;omega)
  have pair := Offers.finish (tree hk lo hi j k (Nat.le_refl _) fit)
    (Nat.two_pow_pos _) enough (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.pow_pos (by decide)) (Nat.two_pow_pos _) few
  refine pair.relax ?_ ?_ ?_
  · have x := pow2 (by unfold widthBits;omega : 2^(6*k)+1≤widthBits k k)
    rw [Nat.pow_succ] at x
    have := Nat.two_pow_pos (2^(6*k))
    unfold root reach side;omega
  · have v : Cost (alphabet (outer k t k j)) (outer k t k j) := Nat.le_refl _
    exact (((trials_cost p).mul v).up (by unfold extra outer;split <;> omega)).le
  · have x : Cost (blocks t^j) (7+ell k) := by
      rw [blocks,← Nat.pow_mul,Nat.add_mul,Nat.mul_assoc 6,Nat.mul_comm t j]
      exact narrow (short_nat p (by omega))
    have y : Cost (alphabet (innerBits k j)) (innerBits k j) := Nat.le_refl _
    have z : concentration^j≤2^(11*j) := by rw [Nat.pow_mul];exact Nat.le_refl _
    have v := (x.mul y).pow (mulPow z (short_nat p (Nat.le_refl (path k))))
    exact (v.up (by unfold innerBits extra;omega)).le

theorem cut (hk : 4≤k) : ∃ j, 0<j ∧ j^2≤k ∧ k<(j+1)^2 := by
  have top : k<(k+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega))
  suffices ∀ j, k<(j+1)^2 → ∃ r, 0<r ∧ r^2≤k ∧ k<(r+1)^2 from this k top
  intro j
  induction j with
  | zero => simp;omega
  | succ j ih =>
    intro h
    by_cases small : (j+1)^2≤k
    · exact ⟨j+1,Nat.succ_pos _,small,h⟩
    · exact ih (Nat.lt_of_not_ge small)

theorem at_scale (hk : 4≤k) (cap : N≤alphabet (18*k)) :
    ∃ R, (42+3*R)^2≤1000000*k ∧ Jsp158.h N≤alphabet (12*k+R+2) := by
  obtain ⟨j,hj,s,b⟩ := cut hk
  have small : j≤k := Nat.le_trans (by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ hj) s
  have logBound : ell k≤2*(j+1) := by
    have le := Nat.log2_self_le (show k≠0 by omega)
    have lim : k<2^(2*(j+1)) := by
      rw [Nat.mul_comm 2, Nat.pow_mul]
      exact Nat.lt_of_lt_of_le b (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
    exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt lim (Nat.le_trans (pow2 h) le))
  let t := min k (2*(j+1))
  have hi : t≤k := Nat.min_le_left _ _
  have top : t≤2*(j+1) := Nat.min_le_right _ _
  have lo : ell k≤t := Nat.le_min.mpr ⟨ell_le (by omega),logBound⟩
  have fit : k≤(j+1)*t := by
    by_cases h : k≤2*(j+1)
    · rw [show t=k from Nat.min_eq_left h]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rw [show t=2*(j+1) from Nat.min_eq_right (by omega),Nat.mul_left_comm,← Nat.pow_two]
      omega
  have prod : (j+1)*t≤8*k := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ top)
    rw [Nat.mul_left_comm,← Nat.pow_two]
    have v := Nat.pow_le_pow_left (show j+1≤2*j by omega) 2
    rw [Nat.mul_pow] at v
    omega
  refine ⟨extra k t (j+1),?_,use_palette hk (by unfold extra;omega) cap
    (make hk lo hi fit (by omega) prod)⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (show 42+3*extra k t (j+1)≤1000*j by unfold extra;omega) 2)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ s

theorem logarithmic (large : 54≤N.log2.log2) :
    ∃ R, R^2≤1000000*N.log2.log2 ∧
      (Jsp158.h N).log2^3 ≤ N.log2^2 * 2^R := by
  let q := N.log2.log2
  let t := q/18+1
  have hk : 4≤t := by unfold t q;omega
  have lo : 18*t≤q+18 := by unfold t;omega
  have hi : q+1≤18*t := by unfold t;omega
  have tq : t≤q := by unfold t q;omega
  have cap : N≤alphabet (18*t) := by
    have b := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=N.log2)) (pow2 hi)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (pow2 b)
  obtain ⟨r,cost,ok⟩ := at_scale hk cap
  have pos : N.log2≠0 := by intro z;rw [z] at large;contradiction
  refine ⟨42+3*r,Nat.le_trans cost (Nat.mul_le_mul_left _ tq),?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (log_le ok) 3)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le pos) 2))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  apply pow2
  change (12*t+r+2)*3≤q*2+(42+3*r)
  omega

#print axioms at_scale
#print axioms logarithmic
end Routes
end PathWeaverFormal.Alternating

