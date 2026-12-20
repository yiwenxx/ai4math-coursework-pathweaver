import PathWeaverFormal.Alternating.Checks.Tail

/-! A sparse list of sums isolates many coordinates of every moderately small set. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches IsolatedSamples

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

theorem single (P : α → Prop) (xs : List α) (pos : 0<xs.length)
    (lo : xs.length≤64*n*cnt xs P) (hi : 2*n*cnt xs P≤xs.length) :
    (samples xs n).length ≤ 128*cnt (samples xs n) (Isolated P P) := by
  let U (x : α) := ¬P x
  let W := samples xs n
  have miss : W.length ≤ 2*cnt xs U^n := by
    let E (v : Fin n → α) := ∃ i, P (v i)
    have loss : 2*cnt W E ≤ W.length := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (any_bound xs P n))
      rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm W.length]
      exact Nat.mul_le_mul_right _ hi
    have c : cnt W (fun v => ¬E v)=cnt xs U^n := by
      rw [←cnt_all]
      apply cnt_congr
      simp [U,E]
    have := cnt_neg W E
    omega
  have a := isolation xs P P (fun _ h => h) n
  change cnt W _*cnt xs U=n*cnt xs P*cnt xs U^n at a
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ 2*cnt xs U^n*(64*n*cnt xs P) := Nat.mul_le_mul miss lo
    _ = 128*(cnt W (Isolated P P)*cnt xs U) := by rw [a,show 128=2*64 by decide];ac_rfl
    _ ≤ 128*(cnt W (Isolated P P)*xs.length) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cnt_le ..))
    _ = _ := (Nat.mul_assoc ..).symm

variable {a : Nat}

def count (P : Fin m → Prop) := cnt (List.finRange m) P

theorem represent (P : Fin m → Prop) (pos : 0<count P) (cap : count P≤a) :
    ∃ v ∈ samples (List.finRange m) a, P=(fun i => ∃ j, v j=i) := by
  let xs := (List.finRange m).filter (fun i => @decide (P i) (propDecidable _))
  have e (i) : i∈xs ↔ P i := by simp [xs]
  change 0<xs.length at pos
  change xs.length≤a at cap
  let v (j : Fin a) := xs[if j.val<xs.length then j.val else 0]'(by split <;> omega)
  refine ⟨v,mem_samples.mpr (by simp),funext (fun i => propext ⟨?_,?_⟩)⟩
  · intro p
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ((e _).mpr p)
    exact ⟨⟨j,by omega⟩,by simp [v,hj]⟩
  · rintro ⟨j,rfl⟩
    exact (e _).mp (List.getElem_mem _)

def Isolates (f : Fin t → Fin J → Fin m) :=
  ∀ P : Fin m → Prop, m≤64*J*count P → 2*J*count P≤m →
    2*J*successes f (Isolated P P)>m

theorem family (pm : 0<m) (pj : 0<J) (size : m≤2^d)
    (budget : 256*((d+2)*m)≤t*(2*J)) :
    ∃ f : Fin t → Fin J → Fin m, Isolates f := by
  let a := m/(2*J)
  by_cases z : a=0
  · refine ⟨fun _ _ => ⟨0,pm⟩,fun P l h => False.elim ?_⟩
    have g := (Nat.le_div_iff_mul_le (by omega : 0<2*J)).mpr
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..)) h)
    change count P≤a at g
    rw [show count P=0 by omega,Nat.mul_zero] at l
    omega
  let X := samples (List.finRange m) J
  let Y := samples (List.finRange m) a
  let S (v : Fin a → Fin m) (i : Fin m) := ∃ j, v j=i
  have p : 0<X.length := by rw [show X.length=_ from length_samples _ _,List.length_finRange];exact Nat.pow_pos pm
  have c : Y.length<2^(d*a+1) := by
    unfold Y
    rw [length_samples,List.length_finRange]
    have hl := Nat.pow_le_pow_left size a
    rw [← Nat.pow_mul] at hl
    exact Nat.lt_of_le_of_lt hl (Nat.pow_lt_pow_right (by decide) (by omega))
  have cost : 256*(d*a+1+a)≤t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*J)
    apply Nat.le_trans _ budget
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show d*a+1+a≤(d+2)*a by rw [Nat.add_mul];omega))
    rw [Nat.mul_assoc,Nat.mul_comm a]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  obtain ⟨f,h⟩ := simultaneously X Y (fun v => Isolated (S v) (S v)) p c cost
  refine ⟨f,fun P l u => ?_⟩
  have pos : 0<count P := by
    apply Nat.pos_of_ne_zero
    intro no;rw [no,Nat.mul_zero] at l;omega
  have cap : count P≤a := (Nat.le_div_iff_mul_le (by omega : 0<2*J)).mpr (by rwa [Nat.mul_comm])
  obtain ⟨v,hv,eq⟩ := represent P pos cap
  have hit := h v hv
  change X.length≤128*cnt X (Isolated (S v) (S v)) → a<successes f (Isolated (S v) (S v)) at hit
  rw [show S v=P from eq.symm] at hit
  have big := hit (single _ _ (by simpa using pm) (by simpa [count] using l) (by simpa [count] using u))
  exact Nat.lt_of_not_ge (fun no => Nat.not_le_of_lt big
    ((Nat.le_div_iff_mul_le (by omega : 0<2*J)).mpr (by rwa [Nat.mul_comm])))

end
end Checks
end PathWeaverFormal.Alternating
