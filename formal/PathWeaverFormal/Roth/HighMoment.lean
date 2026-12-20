import PathWeaverFormal.Roth.Gram

/-!
From a local convolution deficit to an autocorrelation moment. The sets
C and U only need the inclusion C-(W-W) ⊆ U and a size comparison.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

theorem sm.inject {α β : Type} {xs : List α} {ys : List β}
    (p : α → β) (f : β → Real) (nx : xs.Nodup) (ny : ys.Nodup)
    (ip : Function.Injective p) (inside : ∀ x ∈ xs, p x ∈ ys)
    (nonneg : ∀ y ∈ ys, 0≤f y) : sm xs (fun x => f (p x)) ≤ sm ys f := by
  rw [← sm.map]
  apply sm.contained _ (FiniteTables.map_nodup nx (fun _ _ _ _ e => ip e)) ny nonneg
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact inside _ hx

namespace High
variable {L n v : Nat} [NeZero n]

theorem even (x : Real) : 0≤x^(2*v) := by
  rw [pow_mul]
  exact R.pow0 OrderedRing.sq_nonneg _

private theorem shift_low (W D U : List (G n)) (g : G n → Real)
    (nd : D.Nodup) (nu : U.Nodup)
    (sub : ∀ d ∈ D, ∀ x ∈ W, ∀ y ∈ W, d-(x-y) ∈ U)
    (nonneg : ∀ d, 0≤g d) {b : Real} (bound : ∀ d ∈ D, b≤g d) :
    W.length*(W.length*(D.length*b)) ≤
      sm U (fun t => sm W (fun x => sm W (fun y => g (t+(x-y))))) := by
  rw [sm.swap,← sm.const]
  apply sm.le
  intro x hx
  rw [sm.swap,← sm.const]
  apply sm.le
  intro y hy
  apply le_trans (sm.above (f := g) bound)
  have h := sm.inject (fun d => d-(x-y)) (fun t => g (t+(x-y))) nd nu
    (by intro a b;grind only) (fun d hd => sub d hd _ hx _ hy) (fun _ _ => nonneg _)
  apply le_trans _ h
  exact sm.le (by intro d _;rw [show d-(x-y)+(x-y)=d by grind only];exact le_refl _)

private theorem one {u t : Real} (l : -t-1/8≤u) (r : u≤t+1/8) :
    u^(2*v) ≤ (9/8:Real)^(2*v)*((5/4:Real)^(2*v)+t^(2*v)) := by
  have aux (s : Real) (p : 1≤s) (h : t≤s) :
      u^(2*v) ≤ (9/8:Real)^(2*v)*s^(2*v) := by
    have z := R.mul0 (by grind only : 0≤9/8*s-u) (by grind only : 0≤9/8*s+u)
    rw [← CommSemiring.mul_pow,pow_mul,pow_mul]
    apply R.pow_le OrderedRing.sq_nonneg
    grind only
  rcases le_total (a := t) (b := (5/4:Real)) with lo|hi
  · apply le_trans (aux _ (by grind only) lo)
    exact R.mulL (by have := even (v := v) t;grind only) (even _)
  · apply le_trans (aux _ (by grind only) (le_refl _))
    exact R.mulL (by have := even (v := v) (5/4);grind only) (even _)

def exponent (L : Nat) := 2*(8*L)

theorem overhead (p : 0<L) :
    (2:Real)^(L+1)*(9/8:Real)^exponent L * (2*(5/4:Real)^exponent L)
      ≤ (15/8:Real)^exponent L := by
  let v := exponent L
  have h : (2:Real)^(L+2) ≤ (4/3:Real)^v := by
    have s : (2:Real)≤(4/3:Real)^(3:Nat) := by grind only
    have l := R.pow_le (by grind only) s (L+2)
    rw [← pow_mul] at l
    exact le_trans l (R.pow_mono (by grind only) (by unfold v exponent;omega))
  have fact : (15/8:Real)=4/3*(9/8)*(5/4) := by grind only
  rw [fact,CommSemiring.mul_pow,CommSemiring.mul_pow]
  change 2^(L+1)*(9/8:Real)^v * (2*(5/4:Real)^v) ≤ _
  apply le_trans _ (R.mulR (R.mulR h (R.pow0 (by grind only) v)) (R.pow0 (by grind only) v))
  rw [Semiring.pow_succ 2 (L+1)]
  exact le_of_eq (by grind only)

private theorem division {X Y T A B K D U S : Real}
    (ds : 0<D) (us : U≤K*D) (ks : 0<K)
    (ys : 0<Y) (xx : 0≤X) (ss : 0≤S)
    (left : X*(D*A)≤U*S) (right : S≤Y*(X*B+T)) (squeeze : K*Y*(2*B)≤A) :
    X*B ≤ T := by
  have start := le_trans (R.mulL squeeze (R.mul0 xx (le_of_lt ds)))
    (le_trans (le_of_eq (show X*D*A=X*(D*A) by grind only))
      (le_trans left (le_trans (R.mulR us ss) (R.mulL right (R.mul0 (le_of_lt ks) (le_of_lt ds))))))
  have pos := R.mulP (R.mulP ks ds) ys
  apply R.cancelL pos
  grind only

/-- A local, even high moment with no Fourier hypotheses. -/
theorem local_moment (p : 0<L) (W D U : List (G n)) (f F : G n → Real)
    {c : Real} (pc : 0≤c) (nd : D.Nodup) (nu : U.Nodup)
    (pd : 0<D.length) (size : U.length≤2^(L+1)*D.length)
    (sub : ∀ d ∈ D, ∀ x ∈ W, ∀ y ∈ W, d-(x-y) ∈ U)
    (small : ∀ d ∈ D, c*conv f f d≤ -7/8)
    (close : ∀ x ∈ W, ∀ y ∈ W,
      -F (x-y)-1/8 ≤ 1+c*corr f (x-y) ∧ 1+c*corr f (x-y) ≤ F (x-y)+1/8) :
    (W.length:Real)*W.length*(5/4:Real)^exponent L ≤
      sm W (fun x => sm W (fun y => F (x-y)^exponent L)) := by
  let v := exponent L
  let A := (15/8:Real)^v
  let B := (5/4:Real)^v
  let Y := (9/8:Real)^v
  let S := sm W (fun x => sm W (fun y => (1+c*corr f (x-y))^v))
  have core : (W.length:Real)*W.length*(D.length*A)≤(U.length:Real)*S := by
    rw [Semiring.mul_assoc]
    let g := fun t => (1-c*conv f f t)^v
    have bound (d : G n) (hd : d ∈ D) : A≤g d := by
      have := small d hd
      exact R.pow_le (by grind only) (by grind only) _
    exact le_trans (shift_low W D U g nd nu sub (fun _ => even _) bound)
      (sm.below (fun t _ => Gram.moment W f pc t v))
  have high : S ≤ Y*((W.length:Real)*W.length*B +
      sm W (fun x => sm W (fun y => F (x-y)^v))) := by
    have le : S≤sm W (fun x => sm W (fun y => Y*(B+F (x-y)^v))) :=
      sm.le (fun x hx => sm.le (fun y hy =>
        one (close _ hx _ hy).1 (close _ hx _ hy).2))
    simp only [sm.mul,sm.add,sm.const] at le
    exact le_trans le (le_of_eq (by grind only))
  have sz : (U.length:Real)≤(2:Real)^(L+1)*D.length := by
    have := R.nat_le.mpr size
    rw [Semiring.natCast_mul,R.cast_pow] at this
    exact this
  exact division (R.natP pd) sz (R.powP (by grind only) _)
    (R.powP (by grind only) _) (R.mul0 (R.nat0 _) (R.nat0 _))
    (sm.nonneg (fun _ _ => sm.nonneg (fun _ _ => even _))) core high (overhead p)

#print axioms local_moment
end High
end
end PathWeaverFormal.Roth
