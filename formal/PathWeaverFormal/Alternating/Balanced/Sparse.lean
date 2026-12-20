import PathWeaverFormal.Alternating.Checks.Family

/-! A weighted count of small sets. The cost per selected element is
logarithmic in the fan-in, even when the number of columns is much larger. -/
namespace PathWeaverFormal.Alternating.Balanced
open Classical FiniteTables Shell DigitPalette Routes Spread Batches IsolatedSamples
open ProjectionTails Checks
noncomputable section
variable {n m a J t d B : Nat}

private theorem bernoulli (h : n ≤ B) :
    (B+1-n)*(B+1)^n ≤ (B+1)*B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := Nat.mul_le_mul_right B (ih (by omega))
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc (B+1) (B^n)]
    apply Nat.le_trans _ ih'
    rw [← Nat.mul_assoc,Nat.mul_right_comm (B+1-(n+1)),Nat.mul_right_comm (B+1-n)]
    apply Nat.mul_le_mul_right
    rw [show B+1-n=(B+1-(n+1))+1 by omega,Nat.add_mul,Nat.mul_add]
    omega

private theorem weight_bound (h : m ≤ 2*J*a) (pj : 0<J) :
    (4*J+1)^m ≤ 2^a * (4*J)^m := by
  have one : (4*J+1)^(2*J) ≤ 2*(4*J)^(2*J) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*J+1-2*J by omega)
    apply Nat.le_trans (bernoulli (by omega : 2*J≤4*J))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨z,eq⟩ := Nat.exists_eq_add_of_le h
  have full := Nat.pow_le_pow_left one a
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,eq,Nat.pow_add,Nat.pow_add,
    ← Nat.mul_assoc] at full
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ (4*J)) z)) full)
    (Nat.pow_pos (by omega))

private theorem binary_prod {α : Type} (xs : List α) (v : α → Bool) (b : Nat) :
    prod xs (fun i => if v i then 1 else b) = b^cnt xs (fun i => ¬ v i=true) := by
  induction xs with
  | nil => simp [prod,cnt]
  | cons i xs ih =>
    rw [prod_cons,cnt_cons,ih]
    cases v i <;> simp [Nat.pow_succ']

private def bits (v : Fin m → Bool) (i : Fin m) : Prop := v i=true

/-- Each set with at most a ones carries weight at least (4J)^(m-a). -/
private theorem entropy (pj : 0<J) (fan : 4*J≤2^d) (am : a≤m)
    (cap : m≤2*J*(a+1)) :
    cnt (samples [true,false] m) (fun v => count (bits v)≤a) < 2^((d+1)*a+2) := by
  let W (v : Fin m → Bool) := prod (List.finRange m) (fun i => if v i then 1 else 4*J)
  have est := markov (samples [true,false] m) (fun v => count (bits v)≤a) W
    (B:=(4*J)^(m-a)) (by
      intro v hv
      unfold W
      rw [binary_prod]
      apply Nat.pow_le_pow_right (by omega)
      have hn := cnt_neg (List.finRange m) (bits v)
      rw [List.length_finRange] at hn
      unfold count bits at hv
      unfold bits at hn
      omega)
  have ind := independent [true,false] (fun b => if b then 1 else 4*J) m
  change total (samples [true,false] m) W = _ at ind
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at ind
  have val : total (samples [true,false] m) W = (4*J+1)^m := by
    rw [Nat.add_comm (4*J)]
    exact ind
  rw [val] at est
  have b := Nat.le_trans est (weight_bound cap pj)
  rw [show (4*J)^m=(4*J)^(m-a)*(4*J)^a by rw [← Nat.pow_add,Nat.sub_add_cancel am],
      Nat.mul_left_comm] at b
  have c := Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by omega))
  have e := Nat.pow_le_pow_left fan a
  rw [← Nat.pow_mul] at e
  apply Nat.lt_of_le_of_lt (Nat.le_trans c (mulPow (Nat.le_refl _) e))
  exact Nat.pow_lt_pow_right (by decide) (by rw [Nat.add_mul];omega)

theorem sparse_family (pm : 0<m) (pj : 0<J) (fan : 4*J≤2^d)
    (budget : 256*((d+4)*m)≤t*(2*J)) :
    ∃ f : Fin t → Fin J → Fin m, Isolates f := by
  let a := m/(2*J)
  by_cases z : a=0
  · refine ⟨fun _ _ => ⟨0,pm⟩,fun P lo hi => False.elim ?_⟩
    have g : count P≤a := (Nat.le_div_iff_mul_le (by omega : 0<2*J)).mpr
      (by rwa [Nat.mul_comm])
    rw [show count P=0 by omega,Nat.mul_zero] at lo
    omega
  let X := samples (List.finRange m) J
  let Y := (samples [true,false] m).filter
    (fun v => @decide (count (bits v)≤a) (propDecidable _))
  have p : 0<X.length := by
    unfold X
    rw [length_samples,List.length_finRange]
    exact Nat.pow_pos pm
  have s : Y.length<2^((d+1)*a+2) := by
    apply entropy pj fan (Nat.div_le_self ..)
    have h := Nat.lt_div_mul_add (a:=m) (by omega : 0<2*J)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (2*J) (m/(2*J))]
    omega
  have cost : 256*((d+1)*a+2+a)≤t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*J)
    apply Nat.le_trans _ budget
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (show (d+1)*a+2+a≤(d+4)*a by simp only [Nat.add_mul];omega))
    rw [Nat.mul_assoc,Nat.mul_comm a]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  obtain ⟨f,h⟩ := simultaneously X Y (fun v => Isolated (bits v) (bits v)) p s cost
  refine ⟨f,fun P lo hi => ?_⟩
  let v (i : Fin m) := @decide (P i) (propDecidable _)
  have eq : bits v=P := by funext i;simp [bits,v]
  have cap : count P≤a := (Nat.le_div_iff_mul_le (by omega : 0<2*J)).mpr
    (by rwa [Nat.mul_comm])
  have mem : v∈Y := by
    apply List.mem_filter.mpr
    refine ⟨mem_samples.mpr (by intro i;cases e : v i <;> simp),?_⟩
    simp [eq,cap]
  have hit := h v mem
  change X.length≤128*cnt X (Isolated (bits v) (bits v)) →
    a<successes f (Isolated (bits v) (bits v)) at hit
  rw [eq] at hit
  have big := hit (single _ _ (by simpa using pm) (by simpa [count] using lo)
    (by simpa [count] using hi))
  exact Nat.lt_of_not_ge (fun no => Nat.not_le_of_lt big
    ((Nat.le_div_iff_mul_le (by omega : 0<2*J)).mpr (by rwa [Nat.mul_comm])))

end
end PathWeaverFormal.Alternating.Balanced
