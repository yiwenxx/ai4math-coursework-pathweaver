import PathWeaverFormal.Alternating.Stage

/-! Doubling the cumulative cut keeps both active alphabets below the same final target. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette

variable {k i j t : Nat}
def tax (k j : Nat) := 12500+10*ell k+(50+4*ell k)*j

def Round (k i j : Nat) := Stage k (36*k-12*i) (36*k-6*i+tax k j) (42*k-6*i+tax k j)

theorem finish (hk : 2≤k) (j : Nat) : Round k (2*k) j := by
  unfold Round
  rw [show 36*k-12*(2*k)=12*k by omega]
  exact final_stage (by omega) (Nat.zero_le _) (by unfold tax;omega)

theorem pair_steps (hk : 2≤k) (hi : i+t≤2*k) (lo : ell k≤t) (high : t≤i+3*ell k)
    (next : Round k (i+t) j) : Round k i (j+1) := by
  have delta : tax k (j+1)=tax k j+(50+4*ell k) := by unfold tax;rw [Nat.mul_succ];omega
  have large : 12500+10*ell k≤tax k j := Nat.le_add_right _ _
  let y := 36*k-6*i+tax k j+16
  let z := 42*k-6*(i+t)+tax k j+30+2*ell k
  have later : Stage k (36*k-12*i-6*t) y z := by
    unfold y z
    exact left_step (k:=k) (t:=t) (c:=36*k-12*(i+t)) (a:=18*k-6*(i+t))
      (by omega) (by omega) (by omega) (by omega) lo (by omega) next
      (by omega) (by omega) (by omega)
  unfold Round
  apply right_step (t:=t) (a:=12*k-4*i-2*t) (by omega) (by omega) (by omega)
    (by omega) lo (by omega) later
  · unfold y;omega
  · omega
  · unfold z;omega

theorem schedule (hk : 2≤k) (j : Nat) (i : Nat)
    (room : i=2*k ∨ i+ell k≤2*k)
    (steps : 2*k+2*ell k≤(i+2*ell k)*2^j) : Round k i j := by
  have l := ell_pos k
  induction j generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at steps
    rw [show i=2*k by omega]
    exact finish hk _
  | succ j ih =>
    rcases room with eq | free
    · rw [eq];exact finish hk _
    by_cases last : 2*k-i≤i+3*ell k
    · have z := finish hk j
      have h : i+(2*k-i)=2*k := by omega
      exact pair_steps hk (t:=2*k-i) (by omega) (by omega) last (h.symm ▸ z)
    · let t := i+2*ell k
      have eq : (i+t+2*ell k)*2^j=(i+2*ell k)*2^(j+1) := by
        rw [show i+t+2*ell k=(i+2*ell k)*2 by unfold t;omega,Nat.mul_assoc,Nat.pow_succ']
      exact pair_steps hk (t:=t) (by unfold t;omega) (by unfold t;omega) (by unfold t;omega)
        (ih (i+t) (Or.inr (by unfold t;omega)) (by rw [eq];exact steps))

def excess (k : Nat) := tax k (ell k+1)+30+2*ell k

theorem start (hk : 2≤k) : Stage k (42*k) (42*k+excess k) (42*k+excess k) := by
  have e := ell_le (k:=k) (by omega)
  have h : 2*k+2*ell k≤(0+2*ell k)*2^(ell k+1) := by
    have a := Nat.mul_le_mul (show 2≤0+2*ell k by have := ell_pos k;omega)
      (Nat.mul_le_mul_right 2 (scaled k))
    rw [Nat.pow_succ];omega
  have b := schedule hk _ _ (Or.inr (by omega)) h
  have u : 12500+10*ell k≤tax k (ell k+1) := Nat.le_add_right _ _
  unfold excess
  exact left_step (c:=36*k-12*0) (a:=18*k) (t:=k) (by omega) (by omega)
    (by omega) (by omega) e (by omega) b (by omega) (by omega) (by omega)

end PathWeaverFormal.Alternating
