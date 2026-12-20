import PathWeaverFormal.Roth.Restart.Doubling

/-! A dyadic sequence of spectral moments, with the size losses tracked at every split. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Split
variable {n i j b e : Nat}

def steps (j : Nat) := 64*j+4
def cost (b j i : Nat) := 2^(45+128*b+(192*j+32)*i)
theorem entry_cost (b j : Nat) : entry b j≤cost b j 0 := by
  apply Nat.le_trans Index.entry_upper
  simp only [cost,base,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem next_cost (hi : i<steps j) :
    ht j*draws (1+cost b j i) (2*i)+2 ≤ cost b j (i+1) := by
  have p : 0<cost b j i := Nat.two_pow_pos _
  have a : 1+cost b j i+1 ≤ 2^2*cost b j i := by omega
  have t := Nat.mul_le_mul_left (ht j) (Nat.mul_le_mul_left (2^(10+2*i)) a)
  have l : ht j*(2^(10+2*i)*(2^2*cost b j i))≤
      2^(43+128*b+(192*j+32)*(i+1)) := by
    simp only [ht,cost,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold steps at hi
    rw [Nat.mul_succ];omega
  have f := Nat.le_trans t l
  unfold cost at f ⊢
  rw [show 45+128*b+(192*j+32)*(i+1)=2+(43+128*b+(192*j+32)*(i+1)) by omega,
    Nat.pow_add 2 2]
  have := Nat.two_pow_pos (43+128*b+(192*j+32)*(i+1))
  unfold draws;omega

variable [NeZero n] {r : Primitive n} {Γ : List (G n)} {S : Source n} {B X T U : Part n}

theorem double (price : Price S B (ht j)) (hi : i<steps j)
    (loss : Loss U X (1+cost b j i))
    (shift : ∀ x∈X, ∀ y∈T, ∀ z∈T, x-(y-z)∈U)
    (goal : floorGoal i ≤ mass r (weight r S B) X (2^i)) :
    ∃ Y, Y ⊆ T ∧ Loss T Y (cost b j (i+1)) ∧
      floorGoal (i+1) ≤ mass r (weight r S B) Y (2^(i+1)) := by
  let t := 2^i-1
  have eq : t+1=2^i := by have := Nat.two_pow_pos i;unfold t;omega
  obtain ⟨τ,P,ok,s⟩ := make r price X t
  let Q := P.mix X id
  have q : Series r Q (signal r (weight r S B) X t) := s.sub X
  have a : X.avg Q.value=mass r (weight r S B) X (2^i) := eq ▸ read_signal q
  obtain ⟨u,Y,Z,y,z,g⟩ := extract (Panel.mix_valid ok X id) loss shift
    (le_trans (floor_lo i) (le_trans goal (le_of_eq a.symm))) (2*i)
  have c := le_trans g (mixed_le q (weight0 r S B) u Y Z)
  rw [a,← eq] at c
  rw [← eq] at goal
  have h := choose_side (weight0 r S B) eq goal c
  rw [eq,← Nat.pow_succ'] at h
  rcases h with m|m
  · exact ⟨Y,y.1,Loss.more y.2 (next_cost hi),m⟩
  · exact ⟨Z,z.1,Loss.more z.2 (next_cost hi),m⟩

def scaleAt (b e i : Nat) := e+3*i*step (4*b)

theorem margin (W : r.Reg Γ (4*b) (scaleAt b e i))
    (T : r.Reg Γ (4*b) (scaleAt b e (i+1))) (sub : X ⊆ W.I) :
    ∀ x∈X, ∀ y∈T.B, ∀ z∈T.B, x-(y-z)∈W.E := by
  intro x hx y hy z hz
  apply r.enter
  intro k hk
  have := r.gap_sub k x (y-z)
  have := r.gap_sub k y z
  have := W.near (sub hx) k hk
  have := T.inside hy k hk
  have := T.inside hz k hk
  have := rad.twice (show scaleAt b e i+step (4*b)+1+1≤scaleAt b e (i+1) by
    unfold scaleAt;rw [Nat.mul_succ,Nat.add_mul];unfold step;omega)
  have := rad.half (scaleAt b e i+step (4*b))
  grind only

theorem iterate (price : Price S B (ht j)) (hb : 8≤b) (len : Γ.length≤base b^20)
    (W : r.Reg Γ (4*b) e) (sub : X ⊆ W.I) (loss : Loss W.B X (entry b j))
    (hi : target j≤energy S B X) (i : Nat) (li : i≤steps j) :
    ∃ (V : r.Reg Γ (4*b) (scaleAt b e i)) (Y : Part n),
      Y ⊆ V.I ∧ Loss V.B Y (cost b j i) ∧ floorGoal i≤mass r (weight r S B) Y (2^i) := by
  induction i with
  | zero =>
    rw [show scaleAt b e 0=e by simp [scaleAt]]
    refine ⟨W,X,sub,loss.more (entry_cost b j),?_⟩
    rw [energy_series r] at hi
    simp only [Nat.pow_zero,mass,amp,Semiring.pow_one]
    exact le_trans (first_floor j) hi
  | succ i ih =>
    obtain ⟨V,Y,s,h,g⟩ := ih (by omega)
    obtain ⟨T⟩ := (scale hb).regular r len (scaleAt b e (i+1))
    have a : Loss V.E V.B 1 := V.twice
    obtain ⟨Z,u,v,w⟩ := double price li (a.trans h) (margin V T s) g
    exact ⟨T,Z,Part.trans u T.bi,v,w⟩

end Split
end
end PathWeaverFormal.Roth.Restart
