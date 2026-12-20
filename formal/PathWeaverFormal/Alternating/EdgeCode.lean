import PathWeaverFormal.Alternating.Trim

/-! Short descriptions of the face labels of close points. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Sift Empirical ProjectionTails

variable {a e n s C Q r : Nat} {x y : Point n}

def exceptionCost (a Q C : Nat) := marginCost a Q + C*2^(2*a)
def exceptional (a e : Nat) (x y : Point n) (i : Fin n) :=
  x i∈marks a e ∨ width a e ≤ (x i-y i).natAbs

theorem small_exception (reg : regular a e Q x) (h : dist x y≤C*weight e) :
    cnt (List.finRange n) (exceptional a e x y)≤exceptionCost a Q C := by
  let large (i : Fin n) := width a e ≤ (x i-y i).natAbs
  apply Nat.le_trans (cnt_or _ _ large)
  apply Nat.add_le_add reg
  let w := width a e
  have z : w*w*cnt (List.finRange n) large≤dist x y :=
    markov _ large (fun i => sq (x i-y i)) (fun i l => Nat.mul_le_mul l l)
  have b : side e ≤ w*2^a := by
    unfold side w width
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (width_pos a e) (width_pos a e))
  apply Nat.le_trans z
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_left C (Nat.mul_le_mul b b))
  rw [Nat.mul_comm 2 a,Nat.pow_mul,Nat.pow_two]
  exact Nat.le_of_eq (by unfold w;ac_rfl)

def short (s e : Nat) (z : Int) : Fin (s+4) :=
  ⟨(left e z).toNat.log2%(s+4),Nat.mod_lt _ (by omega)⟩

theorem short_exact {z : Int} (hs : e<s) (b : z.natAbs≤side e) :
    (short s e z).val=(left e z).toNat.log2 := by
  have h := Nat.log2_self_le (show (left e z).toNat≠0 by unfold left;omega)
  have c : (left e z).toNat<2^(e+2) := by
    rw [Nat.pow_add];unfold left side at *; have := Nat.two_pow_pos e;omega
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_not_ge fun t => Nat.not_le_of_lt c
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h)

def tags (s e : Nat) (x : Point n) (i : Fin n) :=
  join (short s e (x i)) (short s e (-x i))

def edgeCost (n s a Q C : Nat) := (n*((s+4)*(s+4)))^(exceptionCost a Q C)+1

theorem edges (hn : 0<n) (hs : e<s) (a Q C : Nat) :
    ∃ code : Point n → Fin (edgeCost n s a Q C), ∀ x y,
      Inside (side e) x → Inside (side e) y → regular a e Q x →
      dist x y≤C*weight e → code x=code y → ∀ i, (2*x i-y i).natAbs≤side e := by
  obtain ⟨f,ok⟩ := BlockSelector.sparseWords
    (Nat.mul_pos (by omega : 0<s+4) (by omega : 0<s+4)) hn (exceptionCost a Q C)
  refine ⟨fun x => f (tags s e x),?_⟩
  intro x y hx hy reg h eq i
  have good : tags s e x=tags s e y := by
    apply ok _ _ eq
    apply GridSelection.covered_of_count hn
    apply Nat.le_trans _ (small_exception reg h)
    apply cnt_mono
    intro j _ diff
    apply Classical.byContradiction
    intro none
    obtain ⟨l,t⟩ := (stable (hx j) (fun m => none (Or.inl m))
      (Nat.lt_of_not_ge (fun m => none (Or.inr m) : ¬ width a e≤(x j-y j).natAbs))).2
    exact diff (by simp [tags,short,l,t])
  have tag := join_inj (congrFun good i)
  apply stay (hx i) (hy i)
  exact ⟨(short_exact hs (hx i)).symm.trans
    ((congrArg Fin.val tag.1).trans (short_exact hs (hy i))),
    (short_exact (z:=-x i) hs (by simpa using hx i)).symm.trans
    ((congrArg Fin.val tag.2).trans (short_exact (z:=-y i) hs (by simpa using hy i)))⟩

end PathWeaverFormal.Alternating
