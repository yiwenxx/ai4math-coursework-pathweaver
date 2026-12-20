import PathWeaverFormal.Roth.Lift

/-! Doubling the smaller local set transports its frequency list by
multiplication by the inverse of two. It does not double the rank. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n L b e j i : Nat} [NeZero n] {r : Primitive n}
  {w x y : G n} {Γ : List (G n)} {A K : Part n}

namespace Part

theorem undouble (h : w+w=1) (x : G n) : w*x+w*x=x := by
  rw [← Semiring.right_distrib,h,Semiring.one_mul]

def twice (A : Part n) (h : w+w=1) : Part n :=
  A.image (fun x => x+x) (by
    intro x y e
    have a := undouble h x
    have b := undouble h y
    have c := congrArg (w*·) e
    grind only)

theorem doubled (h : w+w=1) :
    y ∈ A.twice h ↔ ∃ x ∈ A, x+x=y := in_image

theorem card_twice (A : Part n) (h : w+w=1) :
    (A.twice h).xs.length=A.xs.length := by simp only [twice,image,List.length_map]

end Part
namespace Primitive
namespace Reg
variable (P : r.Reg Γ b e) (Q : r.Reg Γ b j)
  (W : r.Reg (Γ.map (·*w)) b i)

theorem nested (le : e+1≤j) : Q.B ⊆ P.B := by
  intro x hx
  apply r.enter
  intro k hk
  exact le_trans (Q.inside hx k hk) (le_trans (rad.mono le) P.lo)

theorem difference (le : e+step b≤j) (x) (hx : x ∈ P.B) (y) (hy : y ∈ Q.B) :
    x-y ∈ P.E :=
  P.minus x hx (fun _ hk => le_trans (Q.inside hy _ hk) (rad.mono le))

theorem half_gap (hx : x ∈ W.B) (k) (hk : k ∈ Γ) :
    r.gap k (w*x)≤rad i := by
  have a := W.inside hx (k*w) (List.mem_map.mpr ⟨k,hk,rfl⟩)
  unfold gap char at *
  rw [← Semiring.mul_assoc]
  exact a

theorem full_gap (h : w+w=1) (hx : x ∈ W.B) (k) (hk : k ∈ Γ) :
    r.gap k x≤2*rad i := by
  have := W.half_gap hx k hk
  have a := r.gap_add k (w*x) (w*x)
  rw [Part.undouble h] at a
  grind only

theorem double_inside (h : w+w=1) (le : j+step b+1≤i)
    (kq : K ⊆ Q.B) (t) (ht : t ∈ K.twice h)
    (x) (hx : x ∈ W.B) (y) (hy : y ∈ W.B) : t-(x-y) ∈ Q.E.twice h := by
  obtain ⟨z,hz,rfl⟩ := (Part.doubled h).mp ht
  apply (Part.doubled h).mpr
  refine ⟨z-(w*x-w*y),Q.minus z (kq hz) ?_,?_⟩
  · intro k hk
    have := W.half_gap hx k hk
    have := W.half_gap hy k hk
    have := r.gap_sub k (w*x) (w*y)
    have := rad.twice le
    grind only
  · have := Part.undouble h x
    have := Part.undouble h y
    grind only

theorem around (h : w+w=1) (le : e+step b+2≤i)
    (t) (ht : t ∈ P.B) (x) (hx : x ∈ W.B) (y) (hy : y ∈ W.B) : t+(x-y) ∈ P.E := by
  apply P.plus t ht
  intro k hk
  have := W.full_gap h hx k hk
  have := W.full_gap h hy k hk
  have := r.gap_sub k x y
  have := rad.fourth le
  grind only

theorem reflected (h : w+w=1) (le : e+step b+1≤j) (kq : K ⊆ Q.B)
    (t) (ht : t ∈ K.twice h) (x) (hx : x ∈ P.B) : t-x ∈ P.E := by
  obtain ⟨z,hz,rfl⟩ := (Part.doubled h).mp ht
  have m : -x ∈ P.B := r.enter (fun k hk => by rw [r.gap_neg];exact r.bounds P.rn hx k hk)
  rw [show z+z-x= -x+(z+z) by grind only]
  apply P.plus _ m
  intro k hk
  have := Q.inside (kq hz) k hk
  have := r.gap_add k z z
  have := rad.twice le
  grind only

private theorem large (loss : Loss P.B A L) (many : 2^(L+L+4)≤P.B.xs.length) :
    16*P.B.size ≤ A.size*A.size := by
  have a : dy L*dy L*16≤P.B.size := by
    have h := R.nat_le.mpr many
    rw [dy.cast,dy.add,dy.add,show dy 4=16 by unfold dy;grind only] at h
    exact h
  have y := R.mono loss.cast loss.cast P.B.s0 (R.mul0 (dy.nn L) A.s0)
  apply R.cancelL (R.mulP (dy.pos L) (dy.pos L))
  have t := R.mulL a P.B.s0
  grind only

theorem trigger (h : w+w=1) (a : e+step b+1≤j) (v : j+step b+1≤i)
    (p : 0<L) (free : Free A) (ab : A ⊆ P.B) (la : Loss P.B A L)
    (ka : K ⊆ A) (kq : K ⊆ Q.B) (lk : Loss Q.B K L)
    (many : 2^(L+L+4)≤P.B.xs.length) :
    (5/4:Real)^High.exponent L ≤ moment A P.B W.B W.B (High.exponent L) := by
  apply initial_moment p W.B (K.twice h) (Q.E.twice h) free ab P.sub (P.large la many)
  · have u := P.small
    have := P.B.s0
    unfold slack at u
    grind only
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := (Part.doubled h).mp ht
    exact ⟨z,ka hz,rfl⟩
  · exact fun t ht x hx => P.reflected Q h a kq _ ht x (ab hx)
  · exact P.around W h (by omega)
  · exact Q.double_inside W h v kq
  · rw [Part.card_twice,Part.card_twice,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans Q.twice (Nat.mul_le_mul_left _ lk)

#print axioms trigger
end Reg
end Primitive
end
end PathWeaverFormal.Roth
