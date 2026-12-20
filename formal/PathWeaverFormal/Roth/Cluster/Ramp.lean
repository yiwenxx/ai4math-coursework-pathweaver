import PathWeaverFormal.Roth.Cluster.Costs
import PathWeaverFormal.Roth.Cluster.Tangent

/-! Larger resolutions take geometrically shorter intervals. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Ramp
open Joint (floor)
variable {b l : Nat} {Z : Nat → Nat}

def target (b : Nat) := floor (fineMesh b)
def length (b : Nat) := 2^(23+64*b-2*digits b)
def width (b l : Nat) := spaceFor l b*length b
def checkpoint (b l : Nat) := first b+64*target b*(width b (fineMesh b)-width b l)
def unit (b : Nat) := 2^(64+128*b-digits b)
def multiplier (b l : Nat) := 2^(9+fineMesh b-l)

theorem step (b l : Nat) : width b (l+1)=2*width b l := by
  unfold width spaceFor
  rw [show 28+(l+1)+64*b=28+l+64*b+1 by omega,Nat.pow_succ',Nat.mul_assoc]

theorem half {l : Nat} (h : l+1≤fineMesh b) :
    checkpoint b l=checkpoint b (l+1)+32*target b*width b (l+1) := by
  have u : width b (l+1)≤width b (fineMesh b) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have q := congrArg (fun x => target b*x) (show
    width b (fineMesh b)-width b l=width b (fineMesh b)-width b (l+1)+width b l by
      rw [step] at *;omega)
  rw [Nat.mul_add] at q
  unfold checkpoint
  rw [Nat.mul_assoc 64,Nat.mul_assoc 64,Nat.mul_assoc 32,step,Nat.mul_left_comm (target b) 2]
  rw [step] at q
  omega

theorem end_le (hb : 8≤b) (l : Nat) : checkpoint b l≤2^(81+128*b) := by
  have u : target b*width b (fineMesh b)=2^(74+128*b) := by
    have := digits_small hb
    simp only [target,Joint.floor,width,spaceFor,length,← Nat.pow_add]
    congr 1;unfold fineMesh;omega
  have t := Nat.mul_le_mul_left (target b) (Nat.sub_le (width b (fineMesh b)) (width b l))
  rw [u] at t
  have : first b≤2^(74+128*b) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 81+128*b=7+(74+128*b) by omega,Nat.pow_add]
  unfold checkpoint
  rw [Nat.mul_assoc 64]
  omega

theorem at_most (hb : 8≤b) (l : Nat) : checkpoint b l≤middleBudget b :=
  Nat.le_trans (end_le hb l) (Nat.pow_le_pow_right (by decide) (by omega))

theorem ramp (hb : 8≤b) (h : l+1≤fineMesh b)
    (inc : ∀ i j, i≤j → Z i≤Z j)
    (start : target b≤Z (checkpoint b (l+1)))
    (stop : Z (checkpoint b l)<4*target b) :
    ∃ d e v, 7*target b≤8*Z d ∧ Window Z 0 (checkpoint b l)
      (spaceFor (l+1) b) (least (l+1)) 8192 (widthCost b b) d e v := by
  have u := digits_small hb
  have g := mesh_le hb
  have large : least (l+1)≤length b :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have sz : multiplier b (l+1)*(spaceFor (l+1) b*length b)*4=unit b := by
    simp only [multiplier,spaceFor,length,unit,show 4=2^2 by decide,← Nat.pow_add]
    congr 1;unfold fineMesh at *;omega
  have fit : 8*checkpoint b (l+1)≤unit b*target b := by
    apply Nat.le_trans (Nat.mul_le_mul_left 8 (end_le hb (l+1)))
    simp only [unit,target,Joint.floor,show 8=2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold fineMesh;omega)
  have back : 262144*unit b≤length b*widthCost b b := by
    simp only [unit,length,widthCost,show 262144=2^18 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨d,e,big,win⟩ := Tilted.line inc large (show 0<target b from Nat.two_pow_pos _)
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) sz fit (half h) back start stop
  exact ⟨d,e,_,big,win⟩

end Ramp
end
end PathWeaverFormal.Roth.Restart.Cluster
