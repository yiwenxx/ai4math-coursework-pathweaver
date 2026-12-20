import PathWeaverFormal.Roth.Harmonics.Factor

/-! The factorial and all multiplicities fit into the original radius budget. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m p q a b d t j : Nat} [NeZero n] {r : Primitive n} {x k : G n} {s : Real}

variable {xs ys : List (G n)} {V Z W : Part n} {u H c : Nat}

variable {Γ Λ : List (G n)} {e : Nat}

theorem lift_cost (hb : 8≤b) (hu : u≤fineMesh b)
    (le : e+5*step (4*b)≤j) :
    (factor u:Real)*rad j≤1/2 ∧ rad j+(factor u:Real)*rad j≤rad (e+4*step (4*b)) := by
  have t := rad.budget (factor_le hb hu)
    (show e+4*step (4*b)+1+256*b≤j by unfold step at *;omega)
  have a := rad.mono (show e+4*step (4*b)+1≤j by unfold step at *;omega)
  have := rad.half (e+4*step (4*b))
  have := rad.at_most (e+4*step (4*b))
  grind only

theorem aux_cost (hb : 8≤b) (hu : u≤fineMesh b)
    (V : r.Reg Γ (4*b) (e+2*step (4*b)))
    (on : ∀ k∈Γ, r.gap k x≤rad (e+4*step (4*b))) (i) (sp : r.Spec V.B 2 i) :
    r.gap i x≤rad (10+u+256*b+1) := by
  have eq : 10+u+256*b+1=10+(u+256*b+1) := by omega
  rw [eq]
  apply amplify (Γ:=Γ) (e:=e+2*step (4*b)+step (4*b)) i _ (u+256*b+1)
  · intro k hk
    have := mesh_le hb
    exact le_trans (on k hk) (rad.mono (by unfold step at *;omega))
  intro t ht
  have := V.spectrum ht i sp
  grind only

theorem shorten (hb : 8≤b) (hu : u≤fineMesh b) (P : Packet r V Z u xs ys)
    (on : ∀ i∈ys, r.gap i x≤rad (e+4*step (4*b))) (z) (hz : z∈xs) :
    r.gap z x≤rad (e+3*step (4*b)) := by
  obtain ⟨i,l,a,p,rfl⟩ := P.src _ hz
  rw [CommRing.mul_comm _ i,swap_gap]
  apply le_trans (mul_gap r x i (2^a))
  apply le_trans (R.mulL (on i l) (R.nat0 _))
  exact rad.budget (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt p))
    (pow_depth hb hu)) (by unfold step;omega)

theorem packet_quiet (hb : 8≤b) (hu : u≤fineMesh b)
    (V : r.Reg Γ (4*b) (e+2*step (4*b)))
    (P : Packet r V.B Z u xs ys)
    (len : xs.length≤2^(256*(4*b)))
    (stop : ∀ k, tall r Z u k → ∃ i : Nat, 0<i ∧ i<2^depth u ∧ ¬r.Away V.B xs ((↑i:G n)*k))
    {y : G n} (lift : x=(↑(factor u):G n)*y)
    (on : ∀ i∈Γ++ys, r.gap i y≤rad (e+4*step (4*b)))
    (high : tall r Z u k) : r.gap k x≤eps u := by
  obtain ⟨i,p,l,w⟩ := stop k high
  apply scale_up hb hu p l lift
  have aux := aux_cost hb hu V (fun j hj => on j (List.mem_append_left _ hj))
  have s := shorten hb hu P (e:=e) (x:=y) (fun j hj => on j (List.mem_append_right _ hj))
  have test := fun h => w (far_from_span (rad.nn _) s aux h)
  have t := rad.budget len (show 10+u+256*b+1+256*(4*b)≤e+3*step (4*b) by
    have := mesh_le hb;unfold step;omega)
  have := rad.half (10+u+256*b)
  grind only

def Tracks (r : Primitive n) (Z : Part n) (u : Nat) (D : Part n) :=
  ∀ x ∈ D, ∀ k, tall r Z u k → r.gap k x≤eps u

theorem extend (hb : 8≤b) (hu : u≤fineMesh b) (B : r.Reg Γ (4*b) e)
    (len : Γ.length≤base b^20) (sub : Z ⊆ B.B) (loss : Loss B.B Z H)
    (pay : c*depth u=limit H 2)
    (limit_ok : limit H 2≤base b^20)
    (budget : c+2≤m) (safe : m≤base b^20) (fin : e+5*step (4*b)≤j) :
    ∃ (Λ : List (G n)) (D : r.Reg Λ (4*b) j),
      Λ.length≤Γ.length+m ∧ Tracks r Z u D.B := by
  have q := Restart.scale hb
  have few := Nat.le_trans limit_ok q.spare
  obtain ⟨V⟩ := q.regular r len (e+2*step (4*b))
  have l : Loss B.E Z (H+1) := by
    rw [Nat.add_comm];exact Loss.trans (show Loss B.E B.B 1 from B.twice) loss
  obtain ⟨xs,ys,P,hy,st⟩ := stop r V.B l (B.buffer V (Part.trans sub B.bi) few) pay
  have hx := Nat.le_trans (Nat.le_of_eq P.len) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hy))
    (Nat.le_trans (Nat.le_of_eq pay) few))
  obtain ⟨Λ,size,move⟩ := lifting r (Γ++ys) (common_pos (2^depth u))
  rw [List.length_append] at size
  have count : Λ.length≤Γ.length+m := by omega
  obtain ⟨D⟩ := r.tune Λ (4*b) j (q.room (by omega))
  refine ⟨Λ,D,count,?_⟩
  intro x h k high
  have a := lift_cost hb hu fin
  obtain ⟨y,xy,on⟩ := move x (rad j) (rad.nn j) a.1 (D.inside h)
  exact packet_quiet hb hu V P hx st xy (fun i hi => le_trans (on i hi) a.2) high

#print axioms extend
end
end PathWeaverFormal.Roth.Restart.Harmonics
