import PathWeaverFormal.Alternating.Chain

/-! The two-thirds exponent with a square-root secondary term in the iterated logarithm. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette

namespace Cascade
variable {k N : Nat}

private theorem rounds (hk : 4≤k) :
    ∃ j, 0<j ∧ j^2*ell k≤k ∧ k<(j+1)^2*ell k := by
  have l := ell_le (k:=k) (by omega)
  have top : k<(k+1)^2*ell k := by
    have u : k+1≤(k+1)^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_trans u (Nat.le_mul_of_pos_right _ (ell_pos _)))
  suffices ∀ j, k<(j+1)^2*ell k → ∃ r, 0<r ∧ r^2*ell k≤k ∧ k<(r+1)^2*ell k from this k top
  intro j
  induction j with
  | zero => simp;omega
  | succ j ih =>
    intro h
    by_cases small : (j+1)^2*ell k≤k
    · exact ⟨j+1,Nat.succ_pos _,small,h⟩
    · exact ih (Nat.lt_of_not_ge small)

private theorem charge_bound (hk : 4≤k) :
    ∃ t j, ell k≤t ∧ t≤k ∧ k≤j*t ∧
      (42+3*charge k t j)^2 ≤ 1000000*k*ell k := by
  obtain ⟨j,hj,s,b⟩ := rounds hk
  let t := min k ((j+1)*ell k)
  have e := ell_pos k
  have h := ell_le (k:=k) (by omega)
  have z : ell k≤j*ell k := Nat.le_mul_of_pos_left _ hj
  have lower : j≤j*ell k := Nat.le_mul_of_pos_right _ e
  have cap : t≤(j+1)*ell k := Nat.min_le_right _ _
  refine ⟨t,j+1,Nat.le_min.mpr ⟨h,Nat.le_mul_of_pos_left _ (by omega)⟩,Nat.min_le_left _ _,?_,?_⟩
  · by_cases low : k≤(j+1)*ell k
    · rw [show t=k from Nat.min_eq_left low]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rw [show t=(j+1)*ell k from Nat.min_eq_right (by omega),← Nat.mul_assoc,← Nat.pow_two]
      exact Nat.le_of_lt b
  · have w : 42+3*charge k t (j+1)≤1000*(j*ell k) := by
      unfold charge
      rw [Nat.succ_mul] at cap
      rw [Nat.mul_comm (40+3*ell k),Nat.succ_mul (j+1),Nat.succ_mul j,Nat.mul_add j,Nat.mul_left_comm j 3]
      omega
    apply Nat.le_trans (Nat.pow_le_pow_left w 2)
    rw [Nat.mul_pow,Nat.mul_pow,show (1000:Nat)^2=1000000 by decide,
      Nat.pow_two (ell k),← Nat.mul_assoc (j^2),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s)

private theorem tag_price (hk : 4≤k) :
    Cost (8^dim k*(1+dim k*(root k-1)^2)) (12*k+4) := by
  have h := (tiny (by decide : 8≤2^3)).pow (Nat.le_refl (2^(12*k)))
  have d := dimension_cost (by omega : 0<k) (by omega : 12*k≤42*k)
  have p : Cost (root k-1) (6*k) := by unfold root;rw [Nat.add_sub_cancel];exact Nat.le_refl _
  have z := (d.mul (p.pow (by decide : 2≤2^1))).succ
  rw [Nat.add_comm 1]
  have := ell_le (k:=k) (by omega)
  exact (h.mul z).up (by omega)

theorem use_palette {r : Nat} (hk : 4≤k) (wide : 3≤r) (cap : N≤alphabet (18*k))
    (h : Palette (dim k) (root k) (trials k) (alphabet (12*k+r)) (alphabet (12*k+r))) :
    Jsp158.h N≤alphabet (12*k+r+2) := by
  have odd : root k%2=1 := by
    have base := Nat.two_pow_pos (6*k)
    unfold root
    generalize 2^(6*k)=i at *
    cases i with
    | zero => omega
    | succ i => rw [Nat.pow_succ];omega
  have size : 4*N≤2^trials k := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
    rw [show 4=2^2 by decide,alphabet,← Nat.pow_add,trials,Nat.pow_add 2 (60*k)]
    have := Nat.two_pow_pos (60*k)
    have := pow2 (by omega : 18*k≤60*k)
    exact pow2 (by omega)
  have big : N≤(root k)^dim k := by
    apply Nat.le_trans cap
    rw [alphabet,show 18*k=6*k+12*k by omega,Nat.pow_add,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  apply Nat.le_trans (Palette.h_le h odd big size)
  have p : Cost (alphabet (12*k+r)) (12*k+r) := Nat.le_refl _
  exact (((tag_price hk).mul (p.mul p)).up (by omega)).le

theorem at_scale (hk : 4≤k) (cap : N≤alphabet (18*k)) :
    ∃ R, (42+3*R)^2≤1000000*k*ell k ∧ Jsp158.h N≤alphabet (12*k+R+2) := by
  obtain ⟨t,j,lo,hi,fit,price⟩ := charge_bound hk
  exact ⟨charge k t j,price,use_palette hk (by unfold charge;omega) cap (initial hk lo hi fit)⟩

theorem log_le {x a : Nat} (h : x≤2^a) : x.log2≤a := by
  by_cases z : x=0
  · simp [z]
  exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) bad)
    (Nat.le_trans (Nat.log2_self_le z) h)

theorem logarithmic (large : 54≤N.log2.log2) :
    ∃ R, R^2≤1000000*N.log2.log2*(N.log2.log2.log2+1) ∧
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
  have up : ell t≤q.log2+1 := by
    have u := Nat.le_trans (Nat.log2_self_le (show t≠0 by omega)) tq
    exact Nat.succ_le_succ (Nat.le_of_not_gt fun h => Nat.not_le_of_lt
      (Nat.lt_log2_self (n:=q)) (Nat.le_trans (pow2 h) u))
  have pos : N.log2≠0 := by intro z;rw [z] at large;contradiction
  refine ⟨42+3*r,Nat.le_trans cost (Nat.mul_le_mul (Nat.mul_le_mul_left _ tq) up),?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (log_le ok) 3)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le pos) 2))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  apply pow2
  change (12*t+r+2)*3≤q*2+(42+3*r)
  omega

#print axioms at_scale
#print axioms logarithmic
end Cascade
end PathWeaverFormal.Alternating
