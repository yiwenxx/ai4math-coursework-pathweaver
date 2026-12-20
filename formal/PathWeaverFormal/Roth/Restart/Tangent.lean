import PathWeaverFormal.Roth.Restart.Mix

/-! Convexity and translated tests on a smaller regular set. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Split
variable {n h d v : Nat}

theorem tangent {x y : Real} (px : 0≤x) (py : 0≤y) (m : Nat) :
    ((m:Real)+1)*(y^m*x) ≤ x^(m+1)+(m:Real)*y^(m+1) := by
  induction m with
  | zero => rw [Semiring.pow_zero,Semiring.pow_one,Semiring.natCast_zero];grind only
  | succ m ih =>
    have a := R.mulR ih px
    have b := R.mul0 (R.mul0 (R.sq (x-y)) (R.pow0 py m)) (show 0≤(m:Real)+1 by
      have := R.nat0 m; grind only)
    simp only [Semiring.pow_succ,Semiring.natCast_add,Semiring.natCast_one] at *
    grind only

theorem average (X : Part n) (g : G n → Real) (p : ∀ i, 0≤g i) (hv : 0<v) :
    (X.avg g)^v≤X.avg (fun i => (g i)^v) := by
  cases v with
  | zero => omega
  | succ m =>
    have z := Part.avg_le (X:=X) (fun i _ => tangent (p i)
      (show 0≤X.avg g from Part.avg_lo (fun i _ => p i)) m)
    simp only [Part.avg_mul,Part.avg_add,Part.avg_const,← Semiring.pow_succ] at z
    grind only

variable [NeZero n] {X W U T : Part n}
theorem lift (g : G n → Real) (nn : ∀ x, 0≤g x) (hv : 0<v)
    (ls : Loss U X d)
    (shift : ∀ i∈X, ∀ x∈T, ∀ y∈T, i-(x-y)∈U) :
    ∃ u, X.avg g ^ v ≤ dy d * T.avg (fun x => T.avg (fun y => g (x-y+u)^v)) := by
  let f : G n → Real := fun i => g i^v
  have h (x) (hx : x∈T) (y) (hy : y∈T) :
      X.avg f ≤ dy d * U.avg (fun u => f (x-y+u)) := by
    have b := sm.inject (fun i => i-(x-y)) (fun u => f (x-y+u)) X.nd U.nd
      (by intro a b;grind only) (fun i hi => shift i hi x hx y hy)
      (fun u _ => R.pow0 (nn _) _)
    simp only [show ∀ i, x-y+(i-(x-y))=i by intro i;grind only] at b
    have cu : U.size≤dy d*X.size := by
      have l := R.nat_le.mpr ls
      rw [Semiring.natCast_mul,dy.cast] at l
      exact l
    have z := R.mulR cu (show 0≤U.avg (fun u => f (x-y+u)) from
      Part.avg_lo (fun u _ => R.pow0 (nn _) _))
    apply R.cancelL X.sp
    rw [Part.mean,show X.size*(dy d*U.avg (fun u => f (x-y+u)))=
      dy d*X.size*U.avg (fun u => f (x-y+u)) by grind only]
    rw [Part.mean] at z
    exact le_trans b z
  have q := Part.avg_lo (X:=T) (fun x hx => Part.avg_lo (X:=T) (fun y hy => h x hx y hy))
  simp only [Part.avg_mul] at q
  rw [show T.avg (fun x => T.avg (fun y => U.avg (fun u => f (x-y+u))))=
      U.avg (fun u => T.avg (fun x => T.avg (fun y => f (x-y+u)))) by
    rw [Part.avg_swap U];apply Part.avg_eq;intro x _;rw [Part.avg_swap]] at q
  rw [← Part.avg_mul] at q
  obtain ⟨u,_,s⟩ := Part.peak q
  exact ⟨u,le_trans (average X g nn hv) s⟩

end Split
end
end PathWeaverFormal.Roth.Restart
