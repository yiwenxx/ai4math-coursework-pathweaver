import PathWeaverFormal.Roth.Walk

/-! A local version of Chang's spectrum lemma. Only the covering of S
by buffered translates of W, and one auxiliary set V, are needed. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n d H m : Nat} [NeZero n] {S V W U : Part n}

namespace Primitive
variable (r : Primitive n) {xs : List (G n)} {k x : G n} {s : Real}

def gap (k x : G n) := (r.char k x-1).mag

theorem gap_zero (k : G n) : r.gap k 0=0 := by
  rw [gap,r.at_zero,show (1:C)-1=0 by grind only,C.mag_zero]

theorem gap_add (k x y : G n) :
    r.gap k (x+y) ≤ r.gap k x+r.gap k y := by
  unfold gap
  rw [r.add]
  exact C.dist_mul (r.mag _ _)

theorem gap_neg (k x : G n) : r.gap k (-x)=r.gap k x := by
  unfold gap
  rw [r.neg,show (r.char k x).conj-1=(r.char k x-1).conj by
    rw [C.conj_sub];rfl,C.mag_conj]

theorem gap_sub (k x y : G n) : r.gap k (x-y) ≤ r.gap k x+r.gap k y := by
  rw [show x-y=x+ -y by grind only,← r.gap_neg k y]
  exact r.gap_add _ _ _

omit [NeZero n] in
theorem gap_symm (k x : G n) : r.gap k x=r.gap x k := by
  unfold gap
  rw [r.symm]

private def Stops (V S : Part n) (d : Nat) (xs : List (G n)) :=
  ∀ k, r.Spec S d k → ¬(r.Away V xs k ∧ r.Away V xs (-k))

omit [NeZero n] in
private theorem choose (V S : Part n) (d m : Nat) :
    (∃ xs, xs.length<m ∧ r.Stops V S d xs) ∨
    (∃ xs, xs.length=m ∧ r.Independent V xs ∧ ∀ k ∈ xs, r.Spec S d k) := by
  induction m with
  | zero => exact Or.inr ⟨[],rfl,by rw [Independent];trivial,by simp⟩
  | succ m ih =>
    rcases ih with ⟨xs,len,st⟩|⟨xs,len,ind,sp⟩
    · exact Or.inl ⟨xs,by omega,st⟩
    by_cases h : ∃ k, r.Spec S d k ∧ r.Away V xs k ∧ r.Away V xs (-k)
    · obtain ⟨k,e,p,q⟩ := h
      refine Or.inr ⟨k::xs,by simp [len],?_,?_⟩
      · rw [Independent];exact ⟨ind,p,q⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact e
        · exact sp _ h
    · exact Or.inl ⟨xs,by omega,fun k e p => h ⟨k,e,p⟩⟩

private theorem stop_small (pd : 0<d) (loss : Loss W S (H+1))
    (buf : ∀ t, reach V (limit H d) t → ∀ x ∈ S, x-t ∈ W) :
    ∃ xs, xs.length<limit H d ∧ r.Stops V S d xs := by
  rcases r.choose V S d (limit H d) with h|⟨xs,len,ind,sp⟩
  · exact h
  have l := r.riesz_lower pd len sp
  have a := r.riesz_upper ind (S:=S) (W:=W) (by rw [len];exact buf)
  have big := le_trans (R.mulL l S.s0) a
  have b := loss.cast
  have c := R.strictR (dy.strict (show H+1+1<H+3 by omega)) S.sp
  rw [dy.add (H+1) 1,dy.one] at c
  grind only

private theorem span (p : 0≤s) (good : ∀ i ∈ xs, r.gap i x≤s)
    (aux : ∀ k, r.Spec V 2 k → r.gap k x≤1/2048)
    (out : 1/2048+(xs.length:Real)*s<r.gap k x) : r.Away V xs k := by
  induction xs generalizing k with
  | nil =>
    rw [Away]
    intro h
    rw [List.length_nil,Semiring.natCast_zero] at out
    have := aux _ h
    grind only
  | cons i xs ih =>
    rw [List.length_cons,Semiring.natCast_succ] at out
    have l := good _ (List.mem_cons_self ..)
    have th := fun j hj => good j (List.mem_cons_of_mem i hj)
    rw [Away]
    refine ⟨ih th (by grind only),ih th ?_,ih th ?_⟩
    · have e := r.gap_sub x (k+i) i
      rw [show k+i-i=k by grind only,r.gap_symm x k,r.gap_symm x (k+i),r.gap_symm x i] at e
      grind only
    · have e := r.gap_add x (k-i) i
      rw [show k-i+i=k by grind only,r.gap_symm x k,r.gap_symm x (k-i),r.gap_symm x i] at e
      grind only

theorem chang (pd : 0<d) (loss : Loss W S (H+1))
    (buf : ∀ t, reach V (limit H d) t → ∀ x ∈ S, x-t ∈ W) :
    ∃ xs : List (G n), xs.length<limit H d ∧
      ∀ (x : G n) (s : Real), 0≤s → (limit H d:Real)*s ≤ 1/2048 →
      (∀ i ∈ xs, r.gap i x≤s) → (∀ k, r.Spec V 2 k → r.gap k x≤1/2048) →
      ∀ k, r.Spec S d k → r.gap k x≤1/1024 := by
  obtain ⟨xs,len,st⟩ := r.stop_small pd loss buf
  refine ⟨xs,len,?_⟩
  intro x s ps a good aux k e
  apply Classical.byContradiction
  intro no
  have l := le_trans (R.mulR (R.nat_le.mpr (Nat.le_of_lt len)) ps) a
  have n : r.gap (-k) x=r.gap k x := by
    rw [r.gap_symm,r.gap_neg,r.gap_symm]
  exact st _ e ⟨r.span ps good aux (by grind only),r.span ps good aux (by grind only)⟩

omit [NeZero n] in
private theorem discard (f : G n → C) (p : ∀ x, (f x).mag=1) (h : S ⊆ W) :
    (sm W.xs f-sm S.xs f).mag ≤ W.size-S.size := by
  have e (X : Part n) : X.size=whole (fun x => if x ∈ X then (1:Real) else 0) := by
    rw [X.sum_indicator,sm.const,Semiring.mul_one];rfl
  rw [← W.sum_indicator f,← S.sum_indicator f,e W,e S]
  unfold whole
  rw [← sm.sub,← sm.sub]
  apply le_trans (sm.mag _ _)
  apply sm.le
  intro y _
  by_cases a : y ∈ S
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_left (show y ∈ W from h a),ite_eq_left (show y ∈ W from h a),
      show f y-f y=0 by grind only,C.mag_zero]
    grind only
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : y ∈ W
  · rw [ite_eq_left b,ite_eq_left b,show f y-0=f y by grind only,p]
    grind only
  · rw [ite_eq_right b,ite_eq_right b,show (0:C)-0=0 by grind only,C.mag_zero]
    grind only

theorem auxiliary (sub : V ⊆ W) (plus : ∀ y ∈ V, y+x ∈ W)
    (le : W.size ≤ (1+1/8192)*V.size) (sp : r.Spec V 2 k) :
    r.gap k x≤1/2048 := by
  let T := V.image (fun y => y+x) (by intro i j e;grind only)
  have a := discard (r.char k) (r.mag k) sub
  have b := discard (r.char k) (r.mag k) (show T ⊆ W by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Part.in_image.mp hy
    exact plus _ hi)
  have c := C.dist_add (sm T.xs (r.char k)) (sm W.xs (r.char k)) (sm V.xs (r.char k))
  rw [C.dist_flip (sm T.xs (r.char k)) (sm W.xs (r.char k))] at c
  have e : sm T.xs (r.char k) = sm V.xs (r.char k)*r.char k x := by
    unfold T Part.image
    simp only [sm.map,r.add,sm.right]
  have eq : (sm T.xs (r.char k)-sm V.xs (r.char k)).mag =
      V.size*(r.coeff V k).mag*r.gap k x := by
    have s : sm V.xs (r.char k)=C.ofR V.size*r.coeff V k := by
      rw [coeff,Part.complex,← Semiring.mul_assoc,← C.ofR_mul,V.sw,C.ofR_one,Semiring.one_mul]
    rw [e,s,show C.ofR V.size*r.coeff V k*r.char k x-C.ofR V.size*r.coeff V k =
      C.ofR V.size*r.coeff V k*(r.char k x-1) by grind only,C.mag_mul,C.mag_mul,C.mag_ofR V.s0]
    rfl
  rw [eq] at c
  have et : T.size=V.size := by simp only [T,Part.size,Part.image,List.length_map]
  rw [et] at b
  unfold Spec at sp
  have g : 0≤r.gap k x := C.mag_nonneg _
  have l := R.mulL (R.mulR sp g) V.s0
  apply R.cancelL V.sp
  grind only

#print axioms chang
#print axioms auxiliary
end Primitive
end
end PathWeaverFormal.Roth
