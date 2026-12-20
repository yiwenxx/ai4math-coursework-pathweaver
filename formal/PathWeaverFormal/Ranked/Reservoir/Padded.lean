import PathWeaverFormal.Ranked.Reservoir.Flux

/-!
Iterate the pairing estimate from full pairs down to zero pairs.
The relative cost of one step is at most 7/5. Two steps therefore
cost strictly less than one extra bit of failure probability.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

variable {F : List α → List α} {P Q w H U : List α} {V D : List (List α)}

variable {j a b m x y : Nat}

theorem back (pos : 0<m)
    (low : 16*a*(3*m*x)≤16*a*(4*y)+3*m*b)
    (hi : a*5^t*y≤7^t*(m*b)) :
    a*5^(t+1)*x≤7^(t+1)*b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<48) pos)
  rw [Nat.pow_succ',Nat.pow_succ' (m:=7)]
  apply Nat.le_trans (Nat.le_of_eq (show 48*m*(a*(5*5^t)*x)=5*5^t*(16*a*(3*m*x))
    by rw [show 48=16*3 by decide];ac_rfl))
  apply Nat.le_trans (Nat.mul_le_mul_left _ low)
  rw [Nat.mul_add,show 5*5^t*(16*a*(4*y))=320*(a*5^t*y) by
        rw [show 320=5*16*4 by decide];ac_rfl,
      show 5*5^t*(3*m*b)=15*(5^t*(m*b)) by rw [show 15=5*3 by decide];ac_rfl]
  have u := Nat.mul_le_mul_right (m*b) (Nat.pow_le_pow_left (by decide : 5≤7) t)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ u))
  rw [←Nat.add_mul,show 48*m*(7*7^t*b)=336*(7^t*(m*b)) by rw [show 336=48*7 by decide];ac_rfl]
  exact Nat.mul_le_mul_right _ (by decide)

theorem return_bound (ok : Robust F s K L 8 P Q V) (nd : U.Nodup) (rate : 16*r*s≤U.length)
    (sw : w.length≤L) (fr : separate w Q)
    (space : (k+k)*L+(k+4)≤K) (step : j+t=k) :
    2^k*5^t*traffic F s P Q w U V k r j ≤
      7^t*(U.length^r*(V.length^k*V.length^j)) := by
  induction t generalizing j with
  | zero =>
    rw [Nat.add_zero] at step
    simp only [step,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    exact stopped ..
  | succ t ih =>
    have a := flow (k:=k) (j:=j) ok nd rate sw fr (Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (show j≤k by omega) k)) _) space)
    have b := ih (j:=j+1) (by omega)
    rw [Nat.pow_add,Nat.mul_comm (2^k)] at a
    rw [Nat.pow_succ' (n:=j),Nat.mul_left_comm (V.length^k),Nat.mul_left_comm (U.length^r)] at b
    exact back ok.pos a b

theorem padded_decay (ok : Robust F s K L 8 P Q V) (nd : U.Nodup)
    (rate : 16*r*s≤U.length) (sw : w.length≤L) (fr : separate w Q)
    (space : (2*d+2*d)*L+(2*d+4)≤K) :
    2^d*mass (words V (2*d)) (words U r) (blocked F s P Q w [])≤V.length^(2*d)*U.length^r := by
  have a := return_bound ok nd rate sw fr space (Nat.zero_add _)
  rw [start,Nat.pow_zero,Nat.mul_one,Nat.mul_comm (U.length^r)] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<7) (n:=2*d))
  rw [←Nat.mul_assoc]
  apply Nat.le_trans _ a
  apply Nat.mul_le_mul_right
  simp only [Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
