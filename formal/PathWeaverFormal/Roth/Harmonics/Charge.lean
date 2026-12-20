import PathWeaverFormal.Roth.Harmonics.Stage

/-! Per-frequency rank is independent of the number of sampling passes. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {b j u : Nat}

def cost (b : Nat) := 2^(288+128*b)
def groups (b j : Nat) := 2^(188+128*b+64*j)
def bits (b j u : Nat) := groups b j*depth u-3

theorem modest (hb : 8≤b) : cost b≤charge b :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show 288+128*b≤288+digits (digits b)+128*b by omega)) (Refine.modest hb)

theorem pay (b j u : Nat) : (2*u+1)*Refine.unitCost b j≤bits b j u := by
  have a : groups b j=256*Refine.unitCost b j := by
    rw [groups,Refine.unitCost,show 256=2^8 by decide,← Nat.pow_add];congr 1;omega
  have e := Nat.mul_le_mul_right (Refine.unitCost b j) (show 2*u+1+3≤256*depth u by unfold depth;omega)
  rw [Nat.add_mul,Nat.mul_assoc 256,Nat.mul_comm (depth u)] at e
  have p : 0<Refine.unitCost b j := Nat.two_pow_pos _
  rw [bits,a,Nat.mul_assoc]
  omega

theorem number (b j u : Nat) : (32*groups b j)*depth u=limit (bits b j u) 2 := by
  have lb : 3≤groups b j := Nat.le_trans (show 3≤2^2 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have e : 3≤groups b j*depth u := Nat.le_trans lb (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  change _=32*(groups b j*depth u-3+3)
  rw [Nat.sub_add_cancel e,Nat.mul_assoc]

theorem affordable (b j : Nat) : 32*groups b j+2≤cost b*bonus j := by
  have p : 0<groups b j := Nat.two_pow_pos _
  apply Nat.le_trans (by omega : 32*groups b j+2≤2^6*groups b j)
  simp only [groups,cost,bonus,ht,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem limit_ok (hb : 8≤b) (hj : j≤b) (hu : u≤fineMesh b) :
    limit (bits b j u) 2≤base b^20 := by
  rw [← number]
  have t : depth u≤2^u :=
    Nat.le_trans (by unfold depth;omega : depth u≤u+1) Nat.lt_two_pow_self
  apply Nat.le_trans (Nat.mul_le_mul_left _ t)
  have := mesh_le hb
  simp only [groups,base,show 32=2^5 by decide,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end PathWeaverFormal.Roth.Restart.Harmonics
