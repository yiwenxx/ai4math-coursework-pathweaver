import PathWeaverFormal.Roth.Restart.Extend

/-! Auxiliary smoothings all use the original frequency list. The spatial chain alone moves forward. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b e j z : Nat} [NeZero n] {r : Primitive n} {Γ : List (G n)}
  {S : Source n} {A B : Part n}

def CaptureAt (r : Primitive n) (A B : Part n) (b baseLength e k : Nat) :=
  ∃ (g : Nat) (Λ : List (G n)) (D : r.Reg Λ (4*b) e) (t : G n),
    0<g ∧ Λ.length≤baseLength+k*g ∧ Reward g (B.size*smooth A D.B t)

def Capture (r : Primitive n) (A B : Part n) (b baseLength e : Nat) :=
  CaptureAt r A B b baseLength e (charge b)

omit [NeZero n] in
theorem reward {g : Nat} {w : Real} (p : 0<g) (h : dy g≤w) : Reward g w := by
  by_cases t : g=1
  · subst g
    rw [dy.one] at h
    exact Reward.low (by grind only)
  · apply Reward.big (k:=0) (by omega)
    rw [dy.zero,Semiring.one_mul];exact h

variable (W : r.Reg Γ (4*b) e) (T : r.Reg Γ (4*b) (e+3*step (4*b)))

private theorem chain_mono (z m : Nat) : W.chain z ⊆ W.chain (z+m) := by
  induction m with
  | zero => exact Part.self _
  | succ m ih => exact Part.trans ih (W.next _)

theorem chain_small (hb : 8≤b) (h : z≤base b^20) :
    W.chain z ⊆ W.I := by
  have z0 := R.mul0 (R.nat0 z) (rad.nn (e+2*step (4*b)))
  have a := rad.spare (Nat.le_trans h (scale hb).spare)
    (show e+step (4*b)+step (4*b)≤e+2*step (4*b) by omega)
  have := rad.half (e+step (4*b))
  have := W.rn
  apply r.mono_ball _ _ Γ <;> grind only

include T in
theorem spatial {k D : Nat} (p : Index b j)
    (at0 : z+(j+1)*base b^12≤base b^20)
    (price : Price S B (ht j)) (time : (D+1)*(ht j*k)<base b^12) :
    ∃ i, i+j*base b^12≤base b^20 ∧ W.chain z ⊆ W.chain i ∧
      Flat S B W.B (W.chain i) (W.chain (i+1)) (ht j) k D ∧
      (W.chain (i+1)).xs.length≤2*W.B.xs.length ∧
      (∀ y ∈ W.chain i, ∀ a ∈ T.B, y+a ∈ W.chain (i+1)) ∧
      (∀ x ∈ W.chain i, ∀ a ∈ T.B, ∀ t ∈ T.B, x+(a-t) ∈ W.chain (i+1)) := by
  obtain ⟨m,ml,s⟩ := plateau price W.B (fun i => W.chain (z+i))
    (fun i _ => W.next _) time
  let i := z+m
  have l : i+1≤base b^20 ∧ i+j*base b^12≤base b^20 := by
    rw [Nat.succ_mul] at at0;unfold i;omega
  have size := Nat.le_trans (Part.length_le
    (Part.trans (chain_small W p.big l.1) W.ie)) W.twice
  have plus (y) (hy : y ∈ W.chain i) (a) (ha : a ∈ T.B) : y+a ∈ W.chain (i+1) :=
    W.move i y hy (fun k hk => le_trans (T.inside ha k hk) (rad.mono (by omega)))
  have diff (x) (hx : x ∈ W.chain i) (a) (ha : a ∈ T.B) (t) (ht : t ∈ T.B) :
      x+(a-t) ∈ W.chain (i+1) := by
    apply W.move i x hx
    intro k hk
    have := T.inside ha k hk
    have := T.inside ht k hk
    have := r.gap_sub k a t
    have := (scale p.big).sb
    have := rad.twice (show e+2*step (4*b)+1≤e+3*step (4*b) by omega)
    grind only
  exact ⟨i,l.2,chain_mono W z m,s,size,plus,diff⟩

include T in
theorem one_round (p : Index b j) (fast : stopAt b≤j) (len : Γ.length≤base b^20)
    (at0 : z+(j+1)*base b^12≤base b^20)
    (price : Price S B (ht j)) (seed : Seed S B W.B (W.chain z) b j)
    (dom : Dominated r A B S) :
    ∃ (i : Nat) (Λ : List (G n)) (D : r.Reg Λ (4*b) (e+delay b)),
      i+j*base b^12≤base b^20 ∧ Λ.length≤Γ.length+charge b*bonus j ∧
      ∀ P : Source n, P.mu=smooth A D.B → Output P B W.B (W.chain i) b j := by
  obtain ⟨i,l,sub,s,size,plus,diff⟩ := spatial W T p at0 price p.time
  have h := seed.grow sub
  obtain ⟨Z,sub,loss,f⟩ := send p price s size h dom plus diff
  obtain ⟨Λ,D,c,quiet⟩ := extend p fast T len sub loss (normal_time p.big)
  exact ⟨i,Λ,D,l,c,fun P => f _ P quiet⟩

theorem finish (p : Index b j) (early : j≤stopAt b) (len : Γ.length≤base b^20)
    (at0 : z≤base b^20)
    (price : Price S B (ht j)) (seed : Seed S B W.B (W.chain z) b j)
    (dom : Dominated r A B S) :
    Capture r A B b Γ.length (e+delay b) := by
  obtain ⟨X,sub,l,h⟩ := seed
  obtain ⟨V,Y,s,c,g⟩ := Split.iterate price p.big len W
    (Part.trans sub (chain_small W p.big at0)) l h (Split.steps j) (Nat.le_refl _)
  have q : Index b 0 := ⟨p.big,by omega⟩
  have a : charge b≤base b^20 := by
    have y := temporary q
    rw [show bonus 0=1 by rfl,Nat.mul_one] at y
    exact y
  obtain ⟨Λ,D,size,quiet⟩ := extendWithin q V len s c (by decide : 0<2)
    (split_bill p early) a (early_time p)
  have still : r.Still Y 2 D.B := by
    intro t ht k spec
    exact le_trans (quiet t ht k spec) (small 0)
  obtain ⟨t,gain⟩ := Split.peak price dom (le_trans (Split.floor_lo _) g) (Split.ready j) still
  exact ⟨1,Λ,D,t,by decide,by rw [Nat.mul_one];exact size,gain⟩

include T in
theorem rounds (p : Index b j) (len : Γ.length≤base b^20)
    (at0 : z+(j+1)*base b^12≤base b^20)
    (price : Price S B (ht j)) (seed : Seed S B W.B (W.chain z) b j)
    (dom : Dominated r A B S) :
    Capture r A B b Γ.length (e+delay b) := by
  induction j using Nat.strongRecOn generalizing z S with
  | ind j ih =>
    by_cases early : j≤stopAt b
    · exact finish W p early len (by omega) price seed dom
    obtain ⟨i,Λ,D,li,rank,f⟩ := one_round W T p (by omega) len at0 price seed dom
    by_cases peak : ∃ t, dy (bonus j)≤B.size*smooth A D.B t
    · obtain ⟨t,hi⟩ := peak
      exact ⟨bonus j,Λ,D,t,ht_pos _,rank,reward (ht_pos _) hi⟩
    have le (t) : B.size*smooth A D.B t≤dy (bonus j) := by
      have h : ¬dy (bonus j)≤B.size*smooth A D.B t := fun g => peak ⟨_,g⟩
      grind only
    obtain ⟨P,eq,hp⟩ := Source.restart le
    have out := f P eq
    cases j with
    | zero => omega
    | succ j =>
      exact ih j (by omega) ⟨p.big,by have := p.len;omega⟩ li hp (out.carry p)
        (decreases r eq B)
end
end PathWeaverFormal.Roth.Restart
