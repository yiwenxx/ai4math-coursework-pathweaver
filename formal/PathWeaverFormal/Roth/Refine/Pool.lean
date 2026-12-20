import PathWeaverFormal.Roth.Refine.Tuples

/-! The accepted rows of the reference tuple form the next sampling pool. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster Shell Empirical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b l j p v m u A E C D d k : Nat} {Y U V T Z W : Part n}
    {P : G n → G n → Prop}

def Shared (Y U T Z : Part n) (P : G n → G n → Prop) (v A m : Nat) :=
  ∃ t ∈ T, ∃ g : Fin m → G n, All.good Y.xs U.xs P (fun _ => True) v A g ∧
    ∀ z ∈ Z, ∃ f : Fin m → G n, All.good Y.xs U.xs P (fun _ => True) v A f ∧
      ∀ x i, P x (f i) ↔ P (x+(z-t)) (g i)

def Invariant (P : G n → G n → Prop) :=
  ∀ x y a z t, y+z=a+t → (P x y ↔ P (x+(z-t)) a)

variable [NeZero n]

theorem reduce (inv : Invariant P) (pm : 0<m)
    (layers : Cluster.Layers Y.xs U.xs P u k)
    (few : 8*A≤2^(2*v)) (many : 16*u≤m) (hk : 4≤k) (pu : 0<u)
    (en : 4*A≤2^(k*u))
    (hit : 2^(2*v)*total Y.xs (fun x => cnt Y.xs (fun y => ¬P x y))≤Y.xs.length*Y.xs.length)
    (sub : Z ⊆ T) (pool : List (G n)) (size : pool.length≤2^E*Y.xs.length)
    (close : ∀ z ∈ Z, 4*m*cnt Y.xs (fun y => y+z ∉ pool)≤Y.xs.length) :
    ∃ I, I ⊆ T ∧ Loss Z I (2+E*m) ∧ Shared Y U T I P k A m := by
  let bad (_ : G n) := True
  have deep := All.false_pos Y.xs U.xs P bad layers many hk
    (Nat.mul_pos (by omega) pu) Y.pos en
  have inj (s : G n) : Function.Injective (fun x => x+s) := by
    intro x y h;grind only
  obtain ⟨w,_,zs,sz,nd,pz,raw,seen⟩ :=
    partial_common Y.xs pool Z.xs _ (fun z y => y+z) Y.pos Z.pos Y.nd pm close
      (fun z _ => inj z) (All.half Y.xs U.xs P bad Y.pos pm few deep hit)
  let I : Part n := ⟨zs,nd Z.nd,pz⟩
  have ht := List.getElem_mem pz
  obtain ⟨g,_,hg,eg⟩ := seen _ ht
  refine ⟨I,Part.trans (show I ⊆ Z from sz) sub,account size raw,zs[0]'pz,
    sub (sz ht),g,hg,?_⟩
  intro z hz
  obtain ⟨f,_,hf,ef⟩ := seen z hz
  exact ⟨f,hf,fun x i => inv _ _ _ _ _ (congrFun (ef.trans eg.symm) i)⟩

theorem next_pool (h : Shared Y U T Z P v A m) (pa : 0<A)
    (layers : Cluster.Layers Y.xs U.xs P u v) (sub : Z ⊆ T)
    (diff : ∀ x ∈ Y, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ pool : List (G n), pool.length≤2^(v*u+1)*Y.xs.length ∧
      ∀ z ∈ Z, A*cnt Y.xs (fun y => y+z ∉ pool)≤Y.xs.length := by
  obtain ⟨t,ht,g,hg,seen⟩ := h
  let rows := U.xs.filter (fun x => @decide (All.pass P x g) (propDecidable _))
  let pool := rows.map (fun x => x+t)
  refine ⟨pool,by rw [show pool.length=rows.length from List.length_map _]; exact accepted _ _ _ layers pa hg,?_⟩
  intro z hz
  obtain ⟨f,hf,align⟩ := seen z hz
  apply Nat.le_trans _ hf.1
  apply Nat.mul_le_mul_left
  apply cnt_mono
  intro x hx no pass
  have ok : All.pass P (x+(z-t)) g :=
    Nat.le_trans pass (cnt_mono (fun i _ => (align x i).mp))
  exact no (List.mem_map.mpr ⟨x+(z-t),List.mem_filter.mpr
    ⟨diff x hx z (sub hz) t ht,@decide_eq_true _ (propDecidable _) ok⟩,by grind only⟩)

end
end PathWeaverFormal.Roth.Restart.Refine
