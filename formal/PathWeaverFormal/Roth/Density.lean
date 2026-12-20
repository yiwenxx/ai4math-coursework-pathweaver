import PathWeaverFormal.Roth.Capture

/-! Localizing a progression-free set while keeping a common translate
for two scales. A pointwise density increment is taken immediately. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n L : Nat} {A B E U V : Part n} {a : Real}

def rel (A B : Part n) := B.wt*A.size
theorem rel.pos (A B : Part n) : 0<rel A B := R.mulP B.wp A.sp
theorem rel.nn (A B : Part n) : 0≤rel A B := le_of_lt (pos _ _)
theorem rel.cancel (A B : Part n) : B.size*rel A B=A.size := by
  rw [rel,← Semiring.mul_assoc,B.sw,Semiring.one_mul]

theorem rel.unit (h : A ⊆ B) : rel A B≤1 :=
  le_trans (R.mulL (Part.size_le h) B.w0) (le_of_eq B.ws)

theorem rel.loss (l : 1≤dy L*rel A B) : Loss B A L := by
  apply dy.lower
  have := R.mulL l B.s0
  rw [Semiring.mul_one,← Semiring.mul_assoc,CommRing.mul_comm B.size,
    Semiring.mul_assoc,rel.cancel] at this
  exact this

variable [NeZero n] {t : G n}

def level (A X : Part n) (t : G n) := A.size*smooth A X t

omit [NeZero n] in
theorem level.count (A X : Part n) (t : G n) :
    level A X t=X.wt*(cnt X.xs (fun i => t+i ∈ A):Real) := by
  have h (i : G n) : A.size*A.mu (t+i) = if t+i ∈ A then 1 else 0 := by
    split
    · rename_i a
      rw [Part.mem_mu a,A.sw]
    · rename_i a
      rw [Part.out_mu a,Semiring.mul_zero]
  rw [level,smooth,← Part.avg_mul]
  simp only [h,Part.avg,sm.indicator]

theorem level.localize (free : Free A) (p : 0<level A U t) :
    ∃ D, D ⊆ U ∧ Free D ∧ rel D U=level A U t ∧
      ∀ x, x ∈ D ↔ x ∈ U ∧ t+x ∈ A := by
  rw [level.count] at p
  let P := fun x => t+x ∈ A
  have nz : 0<cnt U.xs P := by
    apply Classical.byContradiction
    intro no
    have h : cnt U.xs (fun i => t+i ∈ A)=0 := by change cnt U.xs P=0;omega
    rw [h,Semiring.natCast_zero,Semiring.mul_zero] at p
    grind only
  let D := U.keep P nz
  have h (x : G n) : x ∈ D ↔ x ∈ U ∧ t+x ∈ A := Part.kept
  refine ⟨D,fun _ hx => ((h _).mp hx).1,?_,?_,h⟩
  · intro x hx y hy z hz e
    have u := free _ ((h _).mp hx).2 _ ((h _).mp hy).2 _ ((h _).mp hz).2 (by grind only)
    grind only
  · rw [level.count];rfl

theorem smooth.sum (A U : Part n) : whole (smooth A U)=1 := by
  unfold smooth whole
  rw [← Part.avg_sm U (space n) (fun x z => A.mu (z+x))]
  have h (x) : sm (space n) (fun z => A.mu (z+x))=1 := (sm.shift x A.mu).trans A.sum_mu
  simp only [h,Part.avg_const]

theorem level.sum (h : ∀ x ∈ A, ∀ y ∈ U, x-y ∈ E) :
    sm E.xs (level A U)=A.size := by
  have e (t : G n) (no : t ∉ E) : level A U t=0 := by
    have z : smooth A U t=0 := by
      apply Eq.trans _ (U.avg_const 0)
      apply Part.avg_eq
      intro i hi
      apply Part.out_mu
      intro a
      have l := h _ a _ hi
      rw [show t+i-i=t by grind only] at l
      exact no l
    rw [level,z,Semiring.mul_zero]
  have a := E.sum_indicator (level A U)
  have b : whole (level A U)=sm E.xs (level A U) := by
    rw [← a]
    apply sm.eq
    intro t _
    split
    · rfl
    · exact e _ (by assumption)
  rw [← b]
  unfold level whole
  rw [sm.mul]
  change A.size*whole (smooth A U)=_
  rw [smooth.sum,Semiring.mul_one]

def Twin (A B U V : Part n) (t : G n) :=
  1023/1024*rel A B≤level A U t ∧ 1023/1024*rel A B≤level A V t

theorem common (u : ∀ x ∈ A, ∀ y ∈ U, x-y ∈ E) (v : ∀ x ∈ A, ∀ y ∈ V, x-y ∈ E)
    (small : E.size≤slack*B.size) :
    (∃ t, slack*rel A B≤level A U t) ∨ (∃ t, slack*rel A B≤level A V t) ∨
    ∃ t, Twin A B U V t := by
  have h : E.size*(4095/2048*rel A B)≤sm E.xs (fun t => level A U t+level A V t) := by
    rw [sm.add,level.sum u,level.sum v]
    have l := R.mulR small (rel.nn A B)
    rw [Semiring.mul_assoc,rel.cancel] at l
    have := A.s0
    unfold slack at l
    grind only
  obtain ⟨t,_,l⟩ := sm.pick_high E.pos h
  by_cases a : slack*rel A B≤level A U t
  · exact Or.inl ⟨t,a⟩
  by_cases b : slack*rel A B≤level A V t
  · exact Or.inr (Or.inl ⟨t,b⟩)
  refine Or.inr (Or.inr ⟨t,?_⟩)
  unfold Twin
  unfold slack at a b
  have := rel.nn A B
  grind only

private theorem maximum {α : Type} (xs : List α) (p : 0<xs.length) (f : α → Real) :
    ∃ x, ∀ y ∈ xs, f y≤f x := by
  induction xs with
  | nil => simp at p
  | cons x xs ih =>
    by_cases l : 0<xs.length
    · obtain ⟨z,h⟩ := ih l
      by_cases q : f x≤f z
      · refine ⟨z,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|a
        · exact q
        · exact h y a
      · refine ⟨x,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|a
        · exact le_refl _
        · exact le_trans (h y a) (by grind only)
    · rw [List.eq_nil_of_length_eq_zero (by omega : xs.length=0)]
      exact ⟨x,fun y hy => by rw [List.mem_singleton.mp hy];exact le_refl _⟩

theorem peak_energy (A B U : Part n) : ∃ t, energy A B U*rel A B≤level A U t := by
  obtain ⟨t,h⟩ := maximum (space n)
    (by rw [List.length_finRange];exact Nat.zero_lt_of_ne_zero (NeZero.ne n)) (smooth A U)
  have e : whole (fun z => smooth A U z*smooth A U z) ≤ smooth A U t := by
    have l : whole (fun z => smooth A U z*smooth A U z) ≤
        whole (fun z => smooth A U z*smooth A U t) :=
      sm.le (fun i hi => R.mulL (h i hi) (Part.avg_lo (fun x _ => A.mu0 _)))
    have p := smooth.sum A U
    unfold whole at l p
    rwa [sm.right,p,Semiring.one_mul] at l
  refine ⟨t,?_⟩
  rw [energy,cross_eq,CommRing.mul_comm B.size,Semiring.mul_assoc,rel.cancel,level]
  have := R.mulR e A.s0
  grind only

#print axioms common
#print axioms peak_energy
end
end PathWeaverFormal.Roth
