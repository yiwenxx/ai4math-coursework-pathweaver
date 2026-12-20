import PathWeaverFormal.GridSelection

/-!
Local, unconditional integer form of the block selection bound. The
integer double logarithm in the exponent avoids a real-analysis library.
-/
namespace PathWeaverFormal.SubpolynomialGrowth
open GridSelection FiniteTables BlockSelector Jsp158

private theorem bits {k : Nat} (hk : 1024≤k) :
    2*(1+28*(k.log2+1)) ≤ k := by
  have top := Nat.lt_log2_self (n := k)
  have low := Nat.log2_self_le (n := k) (by omega)
  have big : 10≤k.log2 := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k.log2+1≤10)
    omega
  suffices ∀ j : Nat, 10≤j → 2*(1+28*(j+1))≤2^j from Nat.le_trans (this _ big) low
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases lt : j<10
    · rw [show j=9 by omega]; decide
    · have := ih (by omega)
      rw [Nat.pow_succ]; omega

private theorem bucketBound {k : Nat} (hk : 1024≤k) :
    buckets (k^14) ≤ 2^(k^15) := by
  have kp : 0<k := by omega
  have pp : 0<2 := by decide
  have le := Nat.le_of_lt (Nat.lt_log2_self (n := k))
  have b : k^14*k^14+1 ≤ 2^(1+28*(k.log2+1)) := by
    rw [← Nat.pow_add,Nat.pow_add 2 1,Nat.mul_comm 28,Nat.pow_mul,Nat.pow_one,show 14+14=28 by decide]
    have u := Nat.pow_le_pow_left le 28
    have v : 0<k^28 := Nat.pow_pos kp
    omega
  unfold buckets
  apply Nat.le_trans (Nat.pow_le_pow_left b _)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right pp
  calc
    _ ≤ (1+28*(k.log2+1))*(2*k^14) :=
      Nat.mul_le_mul_left _ (by have := Nat.pow_pos kp (n := 14); omega)
    _ = 2*(1+28*(k.log2+1))*k^14 := by ac_rfl
    _ ≤ k*k^14 := Nat.mul_le_mul_right _ (bits hk)
    _ = k^15 := Nat.pow_succ'.symm

private theorem attemptsBound {k : Nat} (hk : 1024≤k) :
    4*k^29 ≤ 2^(k^15) := by
  have kp : 0<k := by omega
  have le : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
  have sq : 1024*k≤k^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hk
  have pow := Nat.pow_le_pow_right kp (by decide : 2≤15)
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left le 29))
  rw [← Nat.pow_mul,show 4=2^2 by decide,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem massBound {k : Nat} (hk : 1024≤k) :
    2*(k*k^2+1)^(k^27) ≤ 2^(k^29) := by
  have kp : 0<k := by omega
  have b : k*k^2+1 ≤ 2^(4*k) := by
    rw [show k*k^2=k^3 from Nat.pow_succ'.symm]
    have le : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
    have h := Nat.pow_le_pow_left le 3
    rw [← Nat.pow_mul] at h
    have pos := Nat.pow_pos kp (n := 3)
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k*3+1≤4*k))
    rw [Nat.pow_succ 2 (k*3)]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b _))
  rw [← Nat.pow_mul,← Nat.pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have u := Nat.mul_le_mul_right (k^28) hk
  have p := Nat.pow_pos kp (n := 28)
  rw [Nat.mul_assoc,show k*k^27=k^28 from Nat.pow_succ'.symm,show k^29 = k*k^28 from Nat.pow_succ']
  omega

theorem parameters {k : Nat} (hk : 1024≤k) :
    Scales (k^27*(k*k^2)) (k^25) (5*k^20) (k^14) (k^29) (2^(k^15))
      ((k*k^2+1)^(k^27)) := by
  have kp : 0<k := by omega
  have pp : 0<2 := by decide
  have count := massBound hk
  refine ⟨Nat.pow_pos kp,Nat.pow_pos kp,count,?_,?_⟩
  · rw [← Nat.pow_mul,← Nat.pow_add,show 15+14=29 by decide]
    have h : 0<(k*k^2+1)^(k^27) := Nat.pow_pos (Nat.succ_pos _)
    omega
  · intro b hb
    have h : b + k^25 ≤ k^5*k^25 := by
      rw [← Nat.pow_succ',← Nat.pow_add] at hb
      rw [← Nat.pow_add]
      exact hb
    have base := half (Nat.pow_pos kp (n := 5)) h
    have amp := Nat.pow_le_pow_left base (5*k^15)
    have eq : k^5*(5*k^15)=5*k^20 := by
      rw [Nat.mul_left_comm,← Nat.pow_add]
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,eq] at amp
    apply Nat.le_trans _ amp
    apply Nat.mul_le_mul_right
    rw [Nat.mul_assoc _ 4]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (bucketBound hk)) (attemptsBound hk))
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right pp (by omega)

/-- No selector assumption remains. -/
theorem selector {k : Nat} (hk : 1024≤k) :
    ∃ T : (Fin (k^27) → Fin (k*k^2+1)) → Fin (10*k^25) → Fin (k^27),
      Selects T (2*k^25) := by
  have prod : k^27*(k*k^2) = k^5*k^25 := by
    rw [← Nat.pow_succ',← Nat.pow_add,← Nat.pow_add]
  have sz : 2*(k^5*(5*k^20))=10*k^25 := by
    rw [Nat.mul_left_comm (k^5),← Nat.pow_add,← Nat.mul_assoc]
  rw [← sz]
  exact grid (Nat.pow_pos (by omega)) (parameters hk) prod

theorem at_scale_unconditional {k N : Nat} (hk : 1024≤k) (odd : k%2=1)
    (size : N≤k^(k^28)) : h N ≤ 2^(80*k^28) := by
  obtain ⟨T,sel⟩ := selector hk
  exact at_scale (by omega) odd size sel

private theorem logBound {a b : Nat} (ha : 0<a) (h : a≤2^b) : a.log2≤b :=
  Nat.le_of_not_gt (fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) bad) (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt ha)) h))

private theorem logLower {a b : Nat} (h : 2^b ≤ a) : b≤a.log2 :=
  Nat.le_of_not_gt (fun bad => Nat.not_le_of_lt (Nat.lt_log2_self (n := a))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : a.log2+1≤b)) h))

private theorem bracket {N s : Nat} (hs : 1024≤s) (hsOdd : s%2=1) (large : s^(s^28)<N) :
    ∃ k : Nat, 1024≤k ∧ k%2=1 ∧ k^(k^28)<N ∧ N≤(k+2)^((k+2)^28) := by
  let f j := s+2*j
  have cover : ∀ j, N ≤ (f j)^((f j)^28) → ∃ k : Nat, 1024≤k ∧ k%2=1 ∧
      k^(k^28)<N ∧ N≤(k+2)^((k+2)^28) := by
    intro j
    induction j with
    | zero => exact fun h => False.elim (Nat.not_le_of_lt large h)
    | succ j ih =>
      intro h
      by_cases le : N≤(f j)^((f j)^28)
      · exact ih le
      refine ⟨f j,by unfold f; omega,by unfold f; omega,by omega,?_⟩
      rw [show f j + 2 = f (j+1) by unfold f; omega]
      exact h
  apply cover N
  have pos : 0<f N := by unfold f; omega
  have one : 1≤(f N)^28 := Nat.pow_pos pos
  exact Nat.le_trans (by unfold f; omega : N≤f N)
    (by simpa using Nat.pow_le_pow_right pos one)

def constant : Nat := 80*2^28*87

/-- h(N) ≤ N^(C / log₂ log₂ N), with floor logs, for all large N. -/
theorem double_log {N s : Nat} (hs : 1024≤s) (hsOdd : s%2=1) (large : s^(s^28)<N) :
    (h N)^(N.log2.log2) ≤ N^constant := by
  obtain ⟨k,hk,odd,lo,hi⟩ := bracket hs hsOdd large
  have pos : 0<k := by omega
  have p2 : 0<2 := by decide
  have lp : 1≤k.log2 := logLower (by omega)
  have np : 0<N := Nat.zero_lt_of_lt lo
  have small : k+2 ≤ 2^(k.log2+2) := by
    have := Nat.lt_log2_self (n := k)
    rw [show k.log2+2=k.log2+1+1 by omega,Nat.pow_succ 2 (k.log2+1)]
    omega
  have first : N.log2 ≤ (k+2)^29 := by
    apply logBound np
    apply Nat.le_trans hi
    rw [show (k+2)^29 = (k+2)*((k+2)^28) from Nat.pow_succ',Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  have ll : N.log2.log2 ≤ 87*k.log2 := by
    by_cases z : N.log2=0
    · rw [z]; simp
    apply logBound (by omega)
    apply Nat.le_trans first
    apply Nat.le_trans (Nat.pow_le_pow_left small _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right p2 (by omega)
  have width : (k+2)^28 ≤ 2^28*k^28 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have core := at_scale_unconditional (k := k+2) (by omega) (by omega) hi
  have e : 80*(k+2)^28*N.log2.log2 ≤ (k.log2*k^28)*constant := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ width) ll)
    unfold constant
    exact Nat.le_of_eq (by ac_rfl)
  calc
    _ ≤ (2^(80*(k+2)^28))^N.log2.log2 := Nat.pow_le_pow_left core _
    _ ≤ 2^((k.log2*k^28)*constant) := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right p2 e
    _ = ((2^k.log2)^(k^28))^constant := by rw [Nat.pow_mul,Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt pos)) _) (Nat.le_of_lt lo)) _

/-- Unconditional integer form of γ = 0. -/
theorem h_subpolynomial (b : Nat) :
    ∃ N₀, ∀ N : Nat, N₀≤N → (h N)^b ≤ N := by
  suffices ∀ s : Nat, 1024≤s → s%2=1 → ∃ N₀, ∀ N : Nat, N₀≤N → (h N)^b ≤ N from
    this 1025 (by decide) (by decide)
  intro s hs hsOdd
  refine ⟨s^(s^28)+1+2^(2^(b*constant):Nat),?_⟩
  intro N hN
  have first : s^(s^28)<N := Nat.le_trans (Nat.le_add_right _ _) hN
  have nz := Nat.zero_lt_of_lt first
  have main := double_log (N := N) hs hsOdd first
  have le := logLower (logLower (show 2^(2^(b*constant):Nat) ≤ N by omega))
  by_cases z : h N=0
  · cases b with
    | zero => rw [Nat.pow_zero]; omega
    | succ b => rw [Nat.pow_succ,z,Nat.mul_zero]; omega
  have small := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<h N) le) main
  rw [Nat.pow_mul] at small
  exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_left bad (by unfold constant; decide : constant≠0)) small

#print axioms selector
#print axioms at_scale_unconditional
#print axioms double_log
#print axioms h_subpolynomial
end PathWeaverFormal.SubpolynomialGrowth
