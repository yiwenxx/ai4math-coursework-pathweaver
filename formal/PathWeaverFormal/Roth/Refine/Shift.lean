import PathWeaverFormal.Roth.Refine.Sampling

/-! The final pool preserves the required mean over translated sets. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster Shell Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n h j D d v b k E e : Nat} [NeZero n]
  {S : Source n} {B W V U T X Y : Part n} {a : Real}

theorem keep_mean_at {budget : Nat} (price : Price S B h) (bound : capAt S B W U (orderK j) D a)
    (pa : 1≤a) (up : a≤energy S B X) (hi : energy S B X≤(1+eps j)*a) (pv : 0<v) (room : d+(h*upperOrder j (2*v)+2)≤D)
    (pv0 : V ⊆ U) (py : Y ⊆ V) (ly : Loss W Y e) (limit : e+(10+j)≤d)
    (near : close S B X Y a)
    (cost : (j+1)*unitCost b k≤budget) (enough : accuracy j k+3≤v) (hv : reserved j≤v) (le : E≤lastBudget b) (de : D≤E)
    (pay : Joint.floor j*(spaceFor j k*v)≤E)
    (layers : ∀ p, p≤j → Cluster.Layers Y.xs U.xs (test S B j a) (weight j k p) (band v p))
    (uw : U.xs.length≤2*W.xs.length)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z t, Z ⊆ T ∧ Loss T Z budget ∧
      (1-3*eps j)*((1-2*eps j)*a) ≤ shifted S B Y X Z t := by
  let P := test S B j a
  let bad := fails S B X j a
  have inj (s : G n) : Function.Injective (fun x => x+s) := by
    intro x y h;grind only
  have u := Part.trans py pv0
  have rare := exceptions price bound pa pv room u ly limit near up hi
  have hit := errors price bound pa pv room u (ly.more (by omega)) near
  have inv : Invariant P := by
    intro x y f z t eq
    unfold P test
    rw [show x+(z-t)-f=x-y by grind only]
  obtain ⟨Z,sub,loss,t,ht,g,hg,seen⟩ := sampling_at inv cost enough hv le pay layers hit uw
    (ly.more (by omega)) (fun y hy => plus y (py hy)) (fun x hx => diff x (py hx))
  refine ⟨Z,t,sub,loss,Part.avg_lo ?_⟩
  intro z hz
  obtain ⟨f,hf,align⟩ := seen z hz
  have l := All.transfer Y.xs U.xs P bad rare (trim hf (lower_acc j k)) (trim hg (lower_acc j k))
    (fun x => x+(z-t)) Y.nd (inj _) (fun x hx => diff x (py hx) z (sub hz) t ht)
    (fun x _ => align x)
  have h := Cluster.pay (Y:=Y) (j:=j) (a:=(1-2*eps j)*a) (fun x => profile S B X (x+(z-t)))
    (R.mul0 (by have := small j;grind only) (by grind only))
    (fun _ => Part.avg_lo (fun _ _ => F_nonneg _ _ _)) l
  unfold profile at h
  simp only [show ∀ x y : G n, x+(z-t)-y=x-y+(z-t) from by intros;grind only] at h
  exact h

theorem keep_mean (price : Price S B h) (bound : capAt S B W U (orderK j) D a)
    (pa : 1≤a) (up : a≤energy S B X) (hi : energy S B X≤(1+eps j)*a) (pv : 0<v) (room : d+(h*upperOrder j (2*v)+2)≤D)
    (pv0 : V ⊆ U) (py : Y ⊆ V) (ly : Loss W Y e) (limit : e+(10+j)≤d)
    (near : close S B X Y a)
    (hl : j≤fineMesh b) (pl : j=0 ∨ j=fineMesh b)
    (hj : k≤b) (hv : reserved j≤v) (le : E≤lastBudget b) (de : D≤E)
    (pay : Joint.floor j*(spaceFor j k*v)≤E)
    (layers : ∀ p, p≤j → Cluster.Layers Y.xs U.xs (test S B j a) (weight j k p) (band v p))
    (uw : U.xs.length≤2*W.xs.length)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z t, Z ⊆ T ∧ Loss T Z (payment b k) ∧
      (1-3*eps j)*((1-2*eps j)*a) ≤ shifted S B Y X Z t := by
  exact keep_mean_at price bound pa up hi pv room pv0 py ly limit near (payment_le hl) (moderate pl hj hv) hv le de pay layers uw plus diff

end
end PathWeaverFormal.Roth.Restart.Refine
