import PathWeaverFormal.Roth.Cluster.Errors

/-! Many shifts preserve the profile of the initial witness. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Shell Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n h j D d v m u e : Nat} [NeZero n]
  {S : Source n} {B W V U T X Y : Part n} {a : Real}

theorem keep_mean (price : Price S B h) (bound : capAt S B W U (orderK j) D a)
    (pa : 1≤a) (up : a≤energy S B X) (hi : energy S B X≤(1+eps j)*a) (pv : 0<v) (room : d+(h*upperOrder j (2*v)+2)≤D)
    (pv0 : V ⊆ U) (py : Y ⊆ V) (ly : Loss W Y e) (limit : e+(10+j)≤d)
    (near : close S B X Y a) (pm : 0<m) (few : 8*2^(10+j)≤2^(2*v))
    (many : 16*u≤m) (hv : 4≤v) (pos : 0<v*u) (enough : 4*2^(10+j)≤2^(v*u))
    (layers : Layers Y.xs U.xs (test S B j a) u v)
    (uw : U.xs.length≤2*W.xs.length)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z t, Z ⊆ T ∧ Loss T Z (1+(e+1)*m) ∧
      (1-3*eps j)*((1-2*eps j)*a) ≤ shifted S B Y X Z t := by
  let P := test S B j a
  let bad := fails S B X j a
  let act := fun z y : G n => y+z
  have inj (s : G n) : Function.Injective (fun x => x+s) := by
    intro x y h;grind only
  have deep := All.false_pos Y.xs U.xs P bad layers many hv pos Y.pos enough
  have u := Part.trans py pv0
  have rare := exceptions price bound pa pv room u ly limit near up hi
  have hit := errors price bound pa pv room u (ly.more (by omega)) near
  obtain ⟨w,_,zs,sub,nd,pos,raw,seen⟩ :=
    Empirical.common Y.xs U.xs T.xs _ act Y.pos T.pos Y.nd (fun z hz y hy => plus y (py hy) z hz)
      (fun z _ => inj z) (All.half Y.xs U.xs P bad Y.pos pm few deep hit)
  let Z : Part n := ⟨zs,nd T.nd,pos⟩
  have ht := List.getElem_mem pos
  obtain ⟨g,_,hg,eg⟩ := seen _ ht
  refine ⟨Z,zs[0]'pos,sub,account ly uw raw,Part.avg_lo ?_⟩
  intro z hz
  obtain ⟨f,_,hf,ef⟩ := seen z hz
  let t := zs[0]'pos
  have align (x) (_ : x∈Y.xs) (i) :
      P x (f i) ↔ P (x+(z-t)) (g i) := by
    have l : f i+z=g i+t := congrFun (ef.trans eg.symm) i
    unfold P test;rw [show x+(z-t)-g i=x-f i by grind only]
  have l := All.transfer Y.xs U.xs P bad rare hf hg (fun x => x+(z-t)) Y.nd (inj _)
    (fun x hx => diff x (py hx) z (sub hz) t (sub ht)) align
  have h := pay (Y:=Y) (j:=j) (a:=(1-2*eps j)*a) (fun x => profile S B X (x+(z-t)))
    (R.mul0 (by have := small j;grind only) (by grind only))
    (fun _ => Part.avg_lo (fun _ _ => F_nonneg _ _ _)) l
  unfold profile at h
  simp only [show ∀ x y : G n, x+(z-t)-y=x-y+(z-t) from by intros;grind only] at h
  exact h

end
end PathWeaverFormal.Roth.Restart.Cluster
