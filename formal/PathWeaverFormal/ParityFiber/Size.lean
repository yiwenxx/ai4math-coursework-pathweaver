import PathWeaverFormal.ParityFiber.Section

/-!
Counting monomials with integer weights. The binomial estimate
is raised to the denominator of the chosen rational cutoff.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

def mass (a c : Nat) (x : Row n) := a^(weight x)*c^(n-weight x)

theorem mass_sum (n a c : Nat) : total (signs n) (mass a c)=(a+c)^n := by
  induction n with
  | zero => simp [mass,weight,signs,samples,ind,cnt,total]
  | succ n ih =>
    have step (b : Bool) : total ((signs n).map (push b)) (mass a c) =
        (if b then a else c)*total (signs n) (mass a c) := by
      rw [← total_mul]
      unfold total
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply,mass,push_weight]
      have l := weight_le x
      cases b
      · simp only [Bool.false_eq_true,ite_false,Nat.add_zero,
          show n+1-weight x=n-weight x+1 by omega,Nat.pow_succ]
        ac_rfl
      · simp only [ite_true,Nat.add_sub_add_right,Nat.pow_succ]
        ac_rfl
    have sum (xs ys : List (Row (n+1))) :
        total (xs++ys) (mass a c)=total xs (mass a c)+total ys (mass a c) := by
      simp [total]
    rw [rows,sum,step,step,ih,Nat.pow_succ',Nat.add_mul]
    simp [Nat.add_comm]

theorem mass_mono {a c l j : Nat} (ac : a≤c) (lj : l≤j) (jn : j≤n) :
    a^j*c^(n-j)≤a^l*c^(n-l) := by
  let k := j-l
  calc
    _ = a^l*a^k*c^(n-j) := by rw [← Nat.pow_add,show l+k=j by unfold k;omega]
    _ ≤ a^l*c^k*c^(n-j) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ac _))
    _ = _ := by rw [Nat.mul_assoc,← Nat.pow_add,show k+(n-j)=n-l by unfold k;omega]

theorem count_power {a c : Nat} (n : Nat) (ac : a≤c) (pos : 0<a+c) :
    (ball n (a*n/(a+c)+1)).length^(a+c)*(a^a*c^c)^n≤((a+c)^(a+c))^n := by
  let j := a*n/(a+c)
  have hj : (a+c)*j≤a*n := Nat.mul_div_le _ _
  have na : a*n≤(a+c)*n := Nat.mul_le_mul_right _ (Nat.le_add_right a c)
  have jn := Nat.le_of_mul_le_mul_left (Nat.le_trans hj na) pos
  have h : (ball n (j+1)).length*(a^j*c^(n-j))≤(a+c)^n := by
    rw [← total_const,← mass_sum,ball,sum_pick]
    apply total_mono
    intro x;split
    · next e => exact mass_mono ac (by omega) jn
    · exact Nat.zero_le _
  have k : (a^a*c^c)^n≤(a^j*c^(n-j))^(a+c) := by
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm j,Nat.mul_comm (n-j)]
    have e : (a+c)*n-a*n=c*n := by rw [Nat.add_mul];omega
    rw [Nat.mul_sub,← e]
    exact mass_mono ac hj na
  have b := Nat.pow_le_pow_left h (a+c)
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul] at b
  exact Nat.le_trans (Nat.mul_le_mul_left _ k) b

def lo (n : Nat) := 54*n/121+1
def hi (n : Nat) := 13*n/121+1

theorem cutoffs (n : Nat) : n < lo n+lo n+hi n := by unfold lo hi;omega

theorem small_low (n : Nat) : (ball n (lo n)).length^121 ≤ (2^120)^n := by
  have h : 121^121≤2^120*(54^54*67^67) := by decide
  have q := Nat.le_trans (count_power (a:=54) (c:=67) n (by decide) (by decide))
    (Nat.pow_le_pow_left h n)
  rw [Nat.mul_pow (2^120)] at q
  exact Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))

theorem small_high (n : Nat) : ((ball n (hi n)).length^2)^121 ≤ (2^120)^n := by
  have h : (121^121)^2≤2^120*(13^13*108^108)^2 := by decide
  have q := Nat.pow_le_pow_left (count_power (a:=13) (c:=108) n (by decide) (by decide)) 2
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
    Nat.mul_comm (13+108),Nat.mul_comm n,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul] at q
  have g := Nat.le_trans q (Nat.pow_le_pow_left h n)
  rw [Nat.mul_pow (2^120)] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

end
end PathWeaverFormal.ParityFiber
