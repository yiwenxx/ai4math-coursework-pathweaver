import PathWeaverFormal.Roth.Sizes

/-! Realizing a spectral increment inside a new regular Bohr set. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical RothBudget
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b q d H e j m : Nat} [NeZero n] {x : Phase} {S : Part n}
namespace Primitive
variable {r : Primitive n} {Γ : List (G n)} {t : G n}

def Still (r : Primitive n) (S : Part n) (d : Nat) (D : Part n) :=
  ∀ t ∈ D, ∀ k, r.Spec S d k → r.gap k t≤1/1024

theorem walk_gap (V : r.Reg Γ b j) (h : reach V.B m t) (i) (hi : i ∈ Γ) :
    r.gap i t≤(m:Real)*rad j := by
  induction m generalizing t with
  | zero =>
    rw [reach] at h
    rw [h,r.gap_zero,Semiring.natCast_zero]
    grind only
  | succ m ih =>
    rw [reach] at h
    obtain ⟨z,hz,y,hy,rfl⟩ := h
    have := ih hy
    have := V.inside hz i hi
    have := r.gap_add i y z
    rw [Semiring.natCast_succ]
    grind only

namespace Reg

theorem buffer (P : r.Reg Γ b e) (V : r.Reg Γ b (e+2*step b))
    (sub : S ⊆ P.I) (few : m≤2^(256*b)) :
    ∀ t, reach V.B m t → ∀ y ∈ S, y-t ∈ P.E := by
  intro t ht y hy
  apply r.enter
  intro i hi
  have a := P.near (sub hy) i hi
  have b1 := walk_gap V ht i hi
  have c := rad.spare few (show e+step b+step b≤e+2*step b by omega)
  have := rad.half (e+step b)
  have := r.gap_sub i y t
  grind only

theorem extend (P : r.Reg Γ b e) (p : Scale b q) (len : Γ.length≤q^20)
    (sub : S ⊆ P.I) (loss : Loss P.B S H) (pd : 0<d)
    (pay : (H+1)*d^2≤2^160*rank b q x) (le : e+4*step b≤j) :
    ∃ (Λ : List (G n)) (D : r.Reg Λ b j),
      Λ.length≤Γ.length+overhead*rank b q x ∧ r.Still S d D.B := by
  have few := p.cheap pay
  obtain ⟨V⟩ := p.regular r len (e+2*step b)
  have h : Loss P.E S (H+1) := by
    rw [Nat.add_comm]
    exact Loss.trans (show Loss P.E P.B 1 from P.twice) loss
  obtain ⟨xs,lt,f⟩ := r.chang pd h (P.buffer V sub few)
  have l : xs.length≤overhead*rank b q x :=
    Nat.le_trans (Nat.le_of_lt lt) (Scale.limit_le pay)
  have a : overhead*rank b q x≤q^20 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (p.small_rank x))
    have u : overhead ≤ q^12 := by
      apply Nat.le_trans _ (Nat.pow_le_pow_left p.big 12)
      unfold overhead
      decide
    exact Nat.le_trans (Nat.mul_le_mul_right _ u) (by rw [← Nat.pow_add];exact Nat.le_refl _)
  have size : (Γ++xs).length≤2*q^20 := by rw [List.length_append];omega
  obtain ⟨D⟩ := r.tune (Γ++xs) b j (p.room size)
  refine ⟨Γ++xs,D,by rw [List.length_append];omega,?_⟩
  intro t ht
  apply f t (rad j) (rad.nn j)
  · have hs := p.sb
    have bound := rad.budget few (show 11+256*b≤j by unfold step at *;omega)
    have ve : dy 11=2048 := by unfold dy;grind only
    have := rad.cancel 11
    rw [ve] at this
    grind only
  · exact fun i hi => D.inside ht _ (List.mem_append_right _ hi)
  · apply V.spectrum
    intro i hi
    exact le_trans (D.inside ht i (List.mem_append_left _ hi)) (rad.mono (by omega))

end Reg

variable {A B : Part n}

def Capture (r : Primitive n) (A B : Part n) (b q base j : Nat) :=
  ∃ (x : Phase) (Λ : List (G n)) (D : r.Reg Λ b j) (S : Part n) (d : Nat),
    Λ.length≤base+overhead*rank b q x ∧ r.Still S d D.B ∧
    Reward (gain b q x) (r.mass A B S d)

theorem realize (p : Scale b q) (len : Γ.length≤q^20)
    (P : r.Reg Γ b e) (T : r.Reg Γ b (e+3*step b))
    (s : r.Survey A B P.B P.I T.B b q) :
    r.Capture A B b q Γ.length (e+7*step b) := by
  obtain ⟨x,S,H,d,src,pd,pay,g⟩ := s
  rcases src with ⟨sub,h⟩|⟨sub,h⟩
  · obtain ⟨Λ,D,l,f⟩ := P.extend p len sub h pd pay (j:=e+7*step b) (by omega)
    exact ⟨x,Λ,D,S,d,l,f,g⟩
  · obtain ⟨Λ,D,l,f⟩ := T.extend p len (Part.trans sub T.bi) h pd pay
      (j:=e+7*step b) (by omega)
    exact ⟨x,Λ,D,S,d,l,f,g⟩

#print axioms realize
end Primitive
end
end PathWeaverFormal.Roth
