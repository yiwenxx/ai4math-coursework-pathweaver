import PathWeaverFormal.Roth.Stage

/-! Termination and the cumulative cost of a density-increment chain. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical RothBudget
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b q g k e M : Nat} {a y : Real} {xs : List Phase}

private def Account (q g : Nat) (a : Real) := dy g≤(dy (q^2)*a)^(65536:Nat)

private theorem total_gain (p : 0≤a) (u : a≤1) (h : Account q g a) : g≤overhead*q^2 := by
  have l := R.mulL u (dy.nn (q^2))
  rw [Semiring.mul_one] at l
  have z := le_trans h (R.pow_le (R.mul0 (dy.nn _) p) l 65536)
  rw [← dy.mul,dy.le_iff] at z
  unfold overhead
  omega

private theorem combine (h : Account q g a) (l : Lift k a y) : Account q (k+g) y := by
  unfold Account at h ⊢
  rw [dy.add]
  rw [CommSemiring.mul_pow] at h ⊢
  apply le_trans (R.mulL h (dy.nn k))
  rw [← Semiring.mul_assoc,CommRing.mul_comm (dy k),Semiring.mul_assoc]
  exact R.mulL l (R.pow0 (dy.nn _) _)

private theorem scales (p : Scale b q) (h : e≤13*step b*xs.length) :
    6*(e+2*step b+2) ≤ overhead*b*(xs.length+1) := by
  have hb := p.hb
  have u := Nat.mul_le_mul_right xs.length (show 6*(13*step b)≤overhead*b
    by unfold step overhead;omega)
  rw [Nat.mul_succ (overhead*b)]
  rw [Nat.mul_assoc] at u
  have t : 6*(2*step b+2)≤overhead*b := by unfold step overhead;omega
  omega

namespace Primitive
variable [NeZero n] {r : Primitive n} {w : G n} {Γ : List (G n)} {A : Part n}

private theorem process (half : w+w=1) (p : Scale b q) (mn : M≤n)
    (P : r.Reg Γ b e) (ab : A ⊆ P.B) (free : Free A)
    (dense : 2≤dy (q^2)*rel A P.B)
    (ac : Account q (xs.map (gain b q)).sum (rel A P.B))
    (len : Γ.length≤1+overhead*(xs.map (rank b q)).sum)
    (sc : e≤13*step b*xs.length)
    (fuel : Nat) (time : overhead*q^2 < (xs.map (gain b q)).sum+fuel) :
    Iteration M b q overhead := by
  induction fuel generalizing e Γ A xs with
  | zero =>
    have := total_gain (rel.nn _ _) (rel.unit ab) ac
    omega
  | succ k ih =>
    have bill := total_gain (rel.nn _ _) (rel.unit ab) ac
    have room := p.capacity bill len
    rcases P.stage half p room ab free dense with stop|more
    · exact ⟨xs,Γ.length,6*(e+2*step b+2),bill,len,scales p sc,Nat.le_trans mn stop⟩
    obtain ⟨x,j,Λ,Q,X,jle,l,sub,f,u⟩ := more
    have next := le_trans dense (R.mulL (u.improve (rel.nn _ _) (rel.nn _ _)) (dy.nn _))
    have pg : 1≤gain b q x := by
      have := p.hb
      have := p.pos
      cases x <;> rw [gain] <;> first | omega | exact Nat.mul_pos p.pos (by omega)
    apply ih (xs:=x::xs) Q sub f next (combine ac u)
    · rw [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
    · rw [List.length_cons,Nat.mul_succ];omega
    · rw [List.map_cons,List.sum_cons];omega

theorem iterate (r : Primitive n) (half : w+w=1) (p : Scale b q) (mn : M≤n)
    (free : Free A) (size : 2*n≤2^(q^2)*A.xs.length) : Iteration M b q overhead := by
  have l : ([0] : List (G n)).length≤q^20 := Nat.pow_pos p.pos
  obtain ⟨P⟩ := p.regular r l 0
  have sub : A ⊆ P.B := by
    intro x _
    apply r.enter
    intro k hk
    rw [List.mem_singleton.mp hk,gap,r.trivial,show (1:C)-1=0 by grind only,C.mag_zero]
    exact P.rn
  have den : 2≤dy (q^2)*rel A P.B := by
    have h := List.Nodup.length_le_of_subset P.B.nd
      (show P.B.xs ⊆ space n from fun _ _ => List.mem_finRange _)
    rw [List.length_finRange] at h
    have c := dy.upper (Nat.le_trans (Nat.mul_le_mul_left 2 h) size)
    rw [Semiring.natCast_mul] at c
    apply R.cancelL P.B.sp
    rw [← Semiring.mul_assoc,CommRing.mul_comm P.B.size (dy _),Semiring.mul_assoc,rel.cancel,
      CommRing.mul_comm P.B.size 2]
    exact c
  have one : (1:Real)≤dy (q^2)*rel A P.B := le_trans (by grind only) den
  have bill : Account q 0 (rel A P.B) := by
    rw [Account,dy.zero]
    exact R.one_le_pow one _
  exact process (xs:=[]) half p mn P sub free den bill (by simp) (by simp)
    (overhead*q^2+1) (by simp)

#print axioms iterate
end Primitive
end
end PathWeaverFormal.Roth
