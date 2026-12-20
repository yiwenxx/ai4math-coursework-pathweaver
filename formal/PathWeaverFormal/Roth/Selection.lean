import PathWeaverFormal.Roth.Incidence

/-! Sifting in the normalization of the local density increment. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables Sift Incidence
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n v L : Nat} {A B X Y : Part n} {M : Real}

def Retains (L v : Nat) (X X' : Part n) :=
  X' ⊆ X ∧ X.xs.length ≤ 2^(L*v+2)*X'.xs.length

variable [NeZero n]

omit [NeZero n] in
private theorem keep_rows {s : Fin v → G n}
    (size : B.xs.length ≤ 2^L*A.xs.length)
    (ok : Eligible X.xs Y.xs (test A) (test A) A.xs.length B.xs.length s) :
    ∃ X' Y' : Part n, Retains L v X X' ∧ Retains L v Y Y' ∧
      rects X.xs Y.xs (test A) (test A) s = pairs X' Y' := by
  let x := X.keep (Sift.kept (test A) s) (large_pos A.pos X.pos ok.1)
  let y := Y.keep (Sift.kept (test A) s) (large_pos A.pos Y.pos ok.2)
  exact ⟨x,y,⟨sub_pick _ _,enough A.pos size ok.1⟩,
    ⟨sub_pick _ _,enough A.pos size ok.2⟩,rfl⟩

theorem sift_mean (hv : 0<v) (size : B.xs.length ≤ 2^L*A.xs.length)
    (big : 1≤moment A B X Y v) :
    ∃ X' Y' : Part n, Retains L v X X' ∧ Retains L v Y Y' ∧
      moment A B X Y v ≤ 2*cross A B X' Y'^v := by
  obtain ⟨s,_,ok,le⟩ := Sift.high_mean (scheme hv big)
  obtain ⟨a,b,ha,hb,e⟩ := keep_rows size ok
  rw [e] at le
  exact ⟨a,b,ha,hb,ordinary le B⟩

omit [NeZero n] in
theorem count_grid (xs ys : List (G n)) (P : G n → G n → Prop) :
    cnt (grid xs ys) (fun p => P p.1 p.2) = Shell.total xs (fun x => cnt ys (P x)) := by
  rw [Empirical.indicator,grid_total]
  simp only [Empirical.indicator]

theorem sift_frequent (hv : 0<v) (size : B.xs.length ≤ 2^L*A.xs.length)
    (big : 1≤moment A B X Y v) (threshold : (2:Real)^(32:Nat)*M^v ≤ moment A B X Y v) :
    ∃ X' Y' : Part n, Retains L v X X' ∧ Retains L v Y Y' ∧
      2^31 * Shell.total X'.xs (fun x => cnt Y'.xs (fun y => ¬ M≤F A B (x-y))) ≤
        X'.xs.length*Y'.xs.length := by
  obtain ⟨s,_,ok,le⟩ := Sift.frequent (scheme hv big)
  obtain ⟨a,b,ha,hb,e⟩ := keep_rows size ok
  rw [e,show (pairs a b).length=a.xs.length*b.xs.length from grid_length _ _] at le
  refine ⟨a,b,ha,hb,?_⟩
  rw [← count_grid a.xs b.xs (fun x y => ¬ M≤F A B (x-y))]
  apply Nat.le_trans _ le
  apply Nat.mul_le_mul_left
  apply cnt_mono
  intro p _ miss
  apply Incidence.rare (B := B)
  apply le_trans _ threshold
  have up : F A B (p.1-p.2) ≤ M := by grind only
  exact R.mulL (R.pow_le (F_nonneg _ _ _) up _) (R.pow0 (by grind only) _)

#print axioms sift_mean
#print axioms sift_frequent
end
end PathWeaverFormal.Roth
