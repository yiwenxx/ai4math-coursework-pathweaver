import PathWeaverFormal.Roth.Harmonics.Kernel

/-! Pull back an arbitrary list of frequencies through a scalar dilation in a cyclic group. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m p q a b d t j : Nat} [NeZero n] {r : Primitive n} {x k : G n} {s : Real}

theorem lifting (r : Primitive n) (Γ : List (G n)) (pm : 0<m) :
    ∃ Λ : List (G n), Λ.length=Γ.length+2 ∧
      ∀ x : G n, ∀ s : Real, 0≤s → (m:Real)*s≤1/2 →
        (∀ i ∈ Λ, r.gap i x≤s) →
        ∃ y : G n, x=(m:G n)*y ∧ ∀ k ∈ Γ, r.gap k y≤s+(m:Real)*s := by
  obtain ⟨d,t,pd,pt,eq,dm,h,he⟩ := divisor n pm
  let quotient (k : G n) : G n := ↑(k.val/m)
  refine ⟨(↑t:G n)::h::Γ.map quotient, by simp,?_⟩
  intro x s ps ms test
  have tg := test (↑t:G n) (by simp)
  have hg := test h (by simp)
  have td : (t:G n)*↑d=0 := by rw [← Semiring.natCast_mul,eq];exact (cast_zero _).mpr (Nat.dvd_refl _)
  have det : (t:G n)*x=0 := by
    apply close_root (r:=r) pd
    · grind only
    rw [← swap_gap,Semiring.one_mul]
    exact le_trans (R.mulL tg (R.nat0 _)) (le_trans (R.mulR
      (R.nat_le.mpr (Nat.le_of_dvd pm dm)) ps) ms)
  have dv : d ∣ x.val := by
    apply Nat.dvd_of_mul_dvd_mul_left pt
    rw [eq,← cast_zero,Semiring.natCast_mul,cast_val]
    exact det
  obtain ⟨u,defx⟩ := dv
  have xu : x=(d:G n)*↑u := by rw [← Semiring.natCast_mul,← defx,cast_val]
  obtain ⟨j,near⟩ := pick_root r eq pt pd (h*↑u)
  let y := h*(↑u:G n)+(↑j:G n)*↑t
  have low : r.gap 1 y≤s := by
    have hj : r.gap (↑d) (h*↑u)=r.gap h x := by
      rw [xu,← swap_gap,← swap_gap,CommRing.mul_comm (↑d:G n)]
    exact le_trans near (le_trans (le_of_eq hj) hg)
  have mt : (m:G n)*↑t=0 := by
    obtain ⟨l,e⟩ := dm
    rw [e,Semiring.natCast_mul]
    grind only
  have xy : x=(m:G n)*y := by unfold y;grind only
  refine ⟨y,xy,?_⟩
  intro k hk
  have a := test (quotient k) (by simp only [List.mem_cons];exact Or.inr (Or.inr (List.mem_map.mpr ⟨k,hk,rfl⟩)))
  have split : k=quotient k*(m:G n)+(↑(k.val%m):G n) := by
    unfold quotient
    rw [CommRing.mul_comm _ (m:G n),← Semiring.natCast_mul,← Semiring.natCast_add,
      Nat.div_add_mod,cast_val]
  have p := r.gap_add y (quotient k*(m:G n)) (↑(k.val%m):G n)
  rw [← split,r.gap_symm y k,r.gap_symm y (_*_),r.gap_symm y (↑(k.val%m):G n),swap_gap,← xy] at p
  have b := mul_gap r y 1 (k.val%m)
  rw [← swap_gap,Semiring.one_mul] at b
  have l := le_trans (R.mulL low (R.nat0 (k.val%m)))
    (R.mulR (R.nat_le.mpr (Nat.le_of_lt (Nat.mod_lt k.val pm))) ps)
  grind only

#print axioms lifting
end
end PathWeaverFormal.Roth.Restart.Harmonics
