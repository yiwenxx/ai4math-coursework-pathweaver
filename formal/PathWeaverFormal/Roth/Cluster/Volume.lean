import PathWeaverFormal.Roth.Cluster.Rounds
import PathWeaverFormal.Roth.Restart.Main

/-! Global cost of the density increments using adaptive energy levels. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {b n : Nat} [NeZero n] {r : Primitive n}

theorem method : Method r b (rate b) (8*step (4*b)) := by
  intro Γ e A B W hb len loss high
  obtain ⟨T⟩ := (scale hb).regular r len (e+3*step (4*b))
  obtain ⟨X,⟨sub,h⟩,g⟩ := start_energy (Nat.pow_pos (base_pos b)) loss high
  have le : base b^2*High.exponent (base b^2)+2≤first b := by
    rw [show base b^2*High.exponent (base b^2)=16*base b^4 by unfold High.exponent;grind only]
    have u := Nat.pow_pos (n:=4) (base_pos b)
    apply Nat.le_trans (by omega : 16*base b^4+2≤2^5*base b^4)
    simp only [base,first,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply rounds W T hb len
  · rw [initial_ht];exact Source.price_start loss
  · refine ⟨X,sub,(show Loss W.B X _ from h).more le,?_⟩
    change (9/8:Real)≤Roth.energy A B X
    apply R.of_pow (Roth.cross_nonneg _ _ _ _) (by decide : 0<4)
    exact le_trans (by grind only) g

def volumeCost (b : Nat) := 2^(352+2*digits b+256*b)

theorem time_bound {e g : Nat} (hb : 8≤b) (pay : g≤65536*base b^2)
    (scale_le : e≤(6*step (4*b)+8*step (4*b))*g) :
    6*(e+2*step (4*b)+2)≤2^(40+digits b+64*b) := by
  have h := enough b
  have s : step (4*b)≤2048*2^digits b := by unfold step;omega
  have l := Nat.le_trans scale_le (Nat.mul_le_mul
    (by omega : 6*step (4*b)+8*step (4*b)≤2^15*2^digits b) pay)
  have u : 2048*2^digits b≤2^15*2^digits b*(65536*base b^2) := by
    have t := Nat.pow_pos (n:=2) (base_pos b)
    have := Nat.le_mul_of_pos_right (2^15*2^digits b) (by omega : 0<65536*base b^2)
    omega
  apply Nat.le_trans (by omega : 6*(e+2*step (4*b)+2)≤2^8*(2^15*2^digits b*(65536*base b^2)))
  simp only [base,show 65536=2^16 by decide,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem final_bound (hb : 8≤b) : Terminal b (rate b) (8*step (4*b)) (volumeCost b) := by
  intro e d g len pay sc
  have l : d≤2^(305+digits b+192*b) := by
    have a := Nat.le_trans len (Nat.add_le_add_left (Nat.mul_le_mul_left _ pay) _)
    have e : rate b*(65536*base b^2)=2^(304+digits b+192*b) := by
      simp only [rate,base,show 65536=2^16 by decide,← Nat.pow_mul,← Nat.pow_add]
      congr 1;omega
    rw [e] at a
    rw [show 305+digits b+192*b=304+digits b+192*b+1 by omega,Nat.pow_succ]
    have := Nat.two_pow_pos (304+digits b+192*b)
    omega
  have a := Nat.mul_le_mul l (time_bound hb pay sc)
  have low : overhead*base b^2≤2^(351+2*digits b+256*b) := by
    simp only [overhead,base,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Nat.pow_add] at a
  have k := Nat.le_trans a (Nat.pow_le_pow_right (by decide)
    (show (305+digits b+192*b)+(40+digits b+64*b)≤351+2*digits b+256*b by omega))
  rw [volumeCost,show 352+2*digits b+256*b=351+2*digits b+256*b+1 by omega,Nat.pow_succ 2]
  omega

end
end PathWeaverFormal.Roth.Restart.Cluster
