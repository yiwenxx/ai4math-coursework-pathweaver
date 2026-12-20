import PathWeaverFormal.Ranked.Lists

/-!
Logarithmic lower bound for the fixed-rank nested selector. Inputs
have sizes g and 2g on a universe of size 3g. The two tables may be
chosen by different functions. The argument uses only containment.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

open UniversalSelector
variable {g p L : Nat}

private theorem many_inputs (h : Scale g p s n L) (F : Input (3*g) → Fin L → Fin (3*g)) :
    ∃ v : Fin L → Fin (3*g), ∃ A : List (Row n), A.Nodup ∧
      2^n≤2^(loss p L)*A.length ∧ ∀ z∈A, weight z=g ∧ F (lowerInput (3*g) z)=v := by
  let S := layer n g
  let pool := samples (ind (3*g)) L
  let f (z : Row n) := F (lowerInput (3*g) z)
  have big : 2^n ≤ (n+1)*(2*S.length) :=
    substantial h.pg (by have := h.ps;omega) h.eq
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) h.space)
  have ne : 0<S.length := Nat.pos_of_ne_zero (fun u => by
    rw [u,Nat.mul_zero] at big;have := Nat.two_pow_pos n;omega)
  obtain ⟨v,_,c⟩ := pigeon S pool f (fun _ _ => mem_samples.mpr
    (fun _ => List.mem_finRange _)) ne
  let A := pick S (fun z => f z=v)
  refine ⟨v,A,nodup_pick _ (nodup_pick _ (sign_nd n)),?_,?_⟩
  · unfold pool at c
    rw [length_samples,ind_len] at c
    apply Nat.le_trans big
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c))
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h.charge
  · intro z hz
    obtain ⟨mem,e⟩ := picked.mp hz
    exact ⟨(picked.mp mem).2,e⟩

theorem missed (F G : Input (3*g) → Fin L → Fin (3*g))
    (big : 2^(131072*(L+1)) ≤ g) :
    ∃ X Y : Input (3*g), count X=g ∧ count Y=2*g ∧
      (∀ i, X i → Y i) ∧ missBoth F G X Y := by
  obtain ⟨p,s,n,h⟩ := scale_of_large big
  obtain ⟨v,A,nd,d,all⟩ := many_inputs h F
  let V := response ([] : List (Fin n)) v
  have left : V.length≤L := palette_len (responsive _ _)
  have short : 8*s*s≤n := Nat.le_trans h.space (by have := h.eq;omega)
  have num : 4*(palette n L).length ≤ (s^16)^reserve L := by rw [palette_size];exact h.many
  have ps : 0<s := by have := h.ps;omega
  obtain ⟨b,bnd,len,r⟩ := bridge (palette n L) left (fun _ h => palette_len h)
    h.pn (Nat.mul_pos (by decide : 0<2) ps) (Nat.pow_pos ps (n:=16)) (Nat.le_refl _)
    h.rate h.enough short num nd d h.fit (by unfold reserve span;omega) h.fee
  let Y := upperInput (3*g) b
  let Q := response b (G Y)
  obtain ⟨z,hz,oz,u,w⟩ := r Q (responsive _ _) (fun _ h => (response_mem.mp h).1)
  obtain ⟨weightz,fz⟩ := all z hz
  refine ⟨lowerInput (3*g) z,Y,?_,?_,?_,collapse F G z b ?_ w⟩
  · rw [lowerInput,extend_count h.width];exact weightz
  · have c : count Y+b.length=n := upper_count h.width b bnd
    have := h.eq;omega
  · rintro i ⟨j,e,hj⟩
    exact ⟨j,e,fun h => Bool.false_ne_true ((oz j h).symm.trans hj)⟩
  · rw [fz]
    exact u

/-- The same logarithmic obstruction holds even when only the two
prescribed ranks of the Boolean grid are queried. -/
theorem logarithmic (F G : Input (3*g) → Fin L → Fin (3*g))
    (ok : ∀ X Y, count X=g → count Y=2*g → (∀ i, X i → Y i) →
      (∃ i, Y (F X i) ∧ ¬X (F X i)) ∨ (∃ j, Y (G Y j) ∧ ¬X (G Y j))) :
    g < 2^(131072*(L+1)) := by
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨X,Y,a,b,c,left,right⟩ := missed F G big
  rcases ok X Y a b c with ⟨i,h,d⟩|⟨j,h,d⟩
  · exact d (left i h)
  · exact d (right j h)

#print axioms missed
#print axioms logarithmic
end PathWeaverFormal.Ranked
