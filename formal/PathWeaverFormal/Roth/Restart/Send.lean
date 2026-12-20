import PathWeaverFormal.Roth.Restart.Target

/-! Choose a rectangle, smooth it, and pass a witness to the next round. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b j : Nat} {S : Source n} {A B W V U T I : Part n}
  {r : Primitive n}

def Seed (S : Source n) (B W V : Part n) (b j : Nat) :=
  ∃ I, I ⊆ V ∧ Loss W I (entry b j) ∧ target j≤energy S B I

theorem Seed.grow (h : Seed S B W V b j) (up : V ⊆ U) : Seed S B W U b j := by
  obtain ⟨I,t,l,g⟩ := h
  exact ⟨I,Part.trans t up,l,g⟩

def Output (S : Source n) (B W V : Part n) (b j : Nat) :=
  ∃ I, I ⊆ V ∧ Loss W I (exit b j) ∧ outgoing j≤energy S B I

theorem Output.carry (h : Output S B W V b (j+1)) (p : Index b (j+1)) :
    Seed S B W V b j := by
  obtain ⟨I,t,l,g⟩ := h
  rw [next_target] at g
  exact ⟨I,t,l.more (p.carry (by omega)),g⟩

variable [NeZero n]

theorem rectangle (p : Index b j) (price : Price S B (ht j))
    (env : Flat S B W V U (ht j) (precision b j) (ceiling b))
    (uw : U.xs.length ≤ 2*W.xs.length)
    (seed : Seed S B W V b j) :
    ∃ e M a X Y, e≤exit b j ∧ 0≤M ∧ 0≤a ∧ 1≤dy (cut j)*a ∧
    outgoing j≤(1-6*eps j)*(a*M) ∧
    Crop S B W V U e j (width b j) M a X Y := by
  let Z := Record.value S B W V (ht j) (precision b j)
  let m := mesh b j (span b j)
  obtain ⟨I,g,h,i⟩ := seed
  have loss : Loss W I m := h.more (mesh_center b j).1
  have hi : 0≤target j := by have := target_lo j;grind only
  have start : 8*order b j≤Z m :=
    Record.witness_le price ⟨I,g,loss,le_trans (start_record b j) (R.pow_le hi i _)⟩
  rcases p.coarse_or_high start with ⟨d,l,w⟩|⟨d,e,l,s,st⟩
  · obtain ⟨d',e,lim,high,st⟩ := p.high_slice (Z:=Z) l w
      (fun {_ _} a => Record.monotone price V.self a)
      (fun _ => Record.bound _ _ _ _ _ _ _)
    obtain ⟨M,a,X,Y,pm,pa,eq,aa,em,c⟩ := crop price env uw st (Nat.le_trans lim p.exit_upper)
    have nn : 0≤M := by grind only
    rw [Semiring.pow_one] at eq
    exact ⟨_,_,_,_,_,lim,nn,pa,aa,high_survives nn pa (precision_pos b j)
      (le_trans (dy.mono high) em) eq,c⟩
  · obtain ⟨M,a,X,Y,pm,pa,eq,aa,em,c⟩ := crop price env uw st (Nat.le_trans l p.exit_upper)
    have up : target j^precision b j≤dy (Z m+1) :=
      le_trans (R.pow_le hi i _) (le_of_lt (Record.cap price g loss))
    change Z m≤Z d+8*span b j at s
    have lo : target j^precision b j≤dy (8*span b j+1)*M^precision b j := by
      apply le_trans up
      apply le_trans (dy.mono (show Z m+1≤8*span b j+1+Z d by omega))
      rw [dy.add]
      exact R.mulL em (dy.nn _)
    have nn : 0≤M := by grind only
    exact ⟨_,_,_,_,_,l,nn,pa,aa,p.low_survives nn pa eq lo,c⟩

theorem send (p : Index b j) (price : Price S B (ht j))
    (env : Flat S B W V U (ht j) (precision b j) (ceiling b))
    (uw : U.xs.length ≤ 2*W.xs.length) (seed : Seed S B W V b j)
    (dom : Dominated r A B S)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z, Z ⊆ T ∧ Loss T Z (cost (ceiling b) j (width b j)) ∧
      ∀ D (P : Source n), Still r Z j D → P.mu=smooth A D → Output P B W V b j := by
  obtain ⟨e,M,a,X,Y,l,pm,pa,aa,lb,c⟩ := rectangle p price env uw seed
  obtain ⟨Z,t,s,h,low⟩ := smooth_crop (width_pos b j) (width_ge b j)
    (Nat.le_trans l p.exit_upper) pm pa c uw plus diff
  refine ⟨_,s,h,fun D P still eq => ?_⟩
  rcases transfer r still dom eq pm pa aa c.ex c.ey low with x|y
  · exact ⟨X,c.px,c.lx.more l,le_trans lb x⟩
  · exact ⟨Y,c.py,c.ly.more l,le_trans lb y⟩
end
end PathWeaverFormal.Roth.Restart
