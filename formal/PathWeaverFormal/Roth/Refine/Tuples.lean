import PathWeaverFormal.Roth.Refine.Rows

/-! Pigeonholing translated tuples when each shift misses a small fraction. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster Shell Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {β γ : Type} {m : Nat}

theorem partial_common (ys pool : List β) (ts : List γ) (ok : (Fin m → β) → Prop)
    (act : γ → β → β)
    (pos : 0<ys.length) (pt : 0<ts.length) (nd : ys.Nodup)
    (pm : 0<m) (closed : ∀ z ∈ ts, 4*m*cnt ys (fun y => act z y ∉ pool)≤ys.length)
    (inj : ∀ z ∈ ts, Function.Injective (act z))
    (good : (samples ys m).length ≤ 2*cnt (samples ys m) ok) :
    ∃ w ∈ samples pool m, ∃ zs : List γ,
      zs ⊆ ts ∧ (ts.Nodup → zs.Nodup) ∧ 0<zs.length ∧
      ts.length*ys.length^m ≤ 4*(pool.length^m*zs.length) ∧
      ∀ z ∈ zs, ∃ v ∈ samples ys m, ok v ∧ (fun i => act z (v i))=w := by
  let vs := samples ys m
  let ws := samples pool m
  let seen (z : γ) (w : Fin m → β) :=
    ∃ v ∈ vs, ok v ∧ (fun i => act z (v i))=w
  have one (z : γ) (hz : z ∈ ts) : vs.length≤4*cnt ws (seen z) := by
    let outside y := act z y ∉ pool
    let bad (v : Fin m → β) := ∃ i, outside (v i)
    have miss : 4*cnt vs bad≤vs.length := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ (cnt_any ys outside m))
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (closed _ hz))
      unfold vs
      rw [length_samples,← Nat.pow_succ',show (m-1).succ=m by omega]
      exact Nat.le_refl _
    let allowed (v : Fin m → β) := ok v ∧ ¬bad v
    have l : cnt vs ok≤cnt vs allowed+cnt vs bad := by
      apply Nat.le_trans _ (cnt_or ..)
      exact cnt_mono (fun v _ h => by by_cases t : bad v; exact Or.inr t;exact Or.inl ⟨h,t⟩)
    have a : cnt vs allowed≤cnt ws (seen z) := by
      apply cnt_inject (samples_nodup nd m) (fun v i => act z (v i))
      · intro v v' eq
        exact funext (fun i => inj _ hz (congrFun eq i))
      · intro v hv h
        exact ⟨mem_samples.mpr (fun i => Classical.byContradiction
          (fun no => h.2 ⟨i,no⟩)),v,hv,h.1,rfl⟩
    change vs.length≤2*cnt vs ok at good
    omega
  have bound : ts.length*ys.length^m ≤ 4*total ws (fun w => cnt ts (fun z => seen z w)) := by
    rw [← count_swap ts ws seen,← length_samples,← total_const,← total_mul]
    exact sum_on _ _ _ one
  have e := Nat.mul_pos pt (Nat.pow_pos (n := m) pos)
  obtain ⟨w,hw,le⟩ := heavy_row _ _ e bound
  let zs := ts.filter (fun z => @decide (seen z w) (propDecidable _))
  change ts.length*ys.length^m ≤ 4*((samples pool m).length*zs.length) at le
  rw [length_samples] at le
  refine ⟨w,hw,zs,(fun _ h => (List.mem_filter.mp h).1),fun nt => nt.filter _,?_,le,?_⟩
  · by_cases n : zs.length=0
    · rw [n,Nat.mul_zero,Nat.mul_zero] at le;omega
    · omega
  · intro z hz
    exact @of_decide_eq_true (seen z w) (propDecidable _) (List.mem_filter.mp hz).2

variable {n E v u A : Nat} {Y Z T : Part n}

theorem account {pool : List (G n)} (cap : pool.length≤2^E*Y.xs.length)
    (raw : T.xs.length*Y.xs.length^m≤4*(pool.length^m*Z.xs.length)) :
    Loss T Z (2+E*m) := by
  unfold Loss
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=m) Y.pos)
  apply Nat.le_trans raw
  apply Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_right Z.xs.length (Nat.pow_le_pow_left cap _)))
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_add,show 4=2^2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem accepted (ys rs : List β) (P : β → β → Prop) (h : Cluster.Layers ys rs P u v)
    (pa : 0<A) {g : Fin m → β} (ok : All.good ys rs P (fun _ => True) v A g) :
    cnt rs (fun x => All.pass P x g)≤2^(v*u+1)*ys.length := by
  let light x := All.light ys P (fun _ => True) v x ∧ All.pass P x g
  let high x := ys.length≤2^v*cnt ys (P x)
  have l : cnt rs light≤ys.length := Nat.le_trans
    (Nat.le_mul_of_pos_left _ pa) ok.2
  have r : cnt rs high≤2^(v*u)*ys.length := by
    have a := h 1 (by decide)
    rw [Nat.one_mul,Nat.one_mul] at a
    exact a
  apply Nat.le_trans _ (Nat.le_trans (cnt_or _ light high)
    (Nat.le_trans (Nat.add_le_add l r) ?_))
  · apply cnt_mono
    intro x _ hx
    by_cases a : high x
    · exact Or.inr a
    · exact Or.inl ⟨⟨trivial,Nat.le_of_not_ge a⟩,hx⟩
  rw [Nat.pow_succ',Nat.mul_assoc]
  have := Nat.le_mul_of_pos_left ys.length (Nat.two_pow_pos (v*u))
  omega

theorem trim {P : β → β → Prop} {bad : β → Prop} {ys rs : List β}
    {g : Fin m → β} {s : Nat} (ok : All.good ys rs P (fun _ => True) v A g)
    (le : s≤A) : All.good ys rs P bad v s g := by
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ le) ok.1,Nat.le_trans ?_ ok.2⟩
  exact Nat.mul_le_mul le (cnt_mono (fun _ _ h => ⟨⟨trivial,h.1.2⟩,h.2⟩))

end
end PathWeaverFormal.Roth.Restart.Refine
