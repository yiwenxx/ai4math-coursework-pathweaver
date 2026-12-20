import PathWeaverFormal.Ranked.Reservoir.Robust
import PathWeaverFormal.Ranked.Reservoir.Main

/-!
A cubic restriction on the number of positions. Apply the pairing
bound to every possible response before choosing the right input.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

variable {F : List α → List α} {P Q w H U : List α} {V D : List (List α)}

def size (d L : Nat) := 24*d^2*(L+1)

theorem budgets (pd : 0<d) :
    (4*d+1)*L≤leftSize d L ∧ (4*d+1)*(4*d*L)+2*d*L≤size d L := by
  have u : d≤d^2 := by simpa using Nat.pow_le_pow_right pd (by decide : 1≤2)
  constructor
  · exact Nat.mul_le_mul (by omega) (by omega)
  rw [size,←Nat.mul_assoc,←Nat.add_mul]
  apply Nat.mul_le_mul _ (Nat.le_succ L)
  rw [show (4*d+1)*(4*d)=16*d^2+4*d by grind]
  omega

theorem unpadded (a : Instance U F D s L d z) (ls : (4*d+1)*L≤s)
    (rs : (4*d+1)*(4*d*L)+2*d*L≤z)
    (num : 4*D.length≤2^d) :
    ∃ Z : List α, Z.Nodup ∧ Z.length≤z ∧ ∀ w∈D, separate w Z →
      ∃ X : List α, X.Nodup ∧ X.length=s ∧ w⊆X ∧ separate X Z ∧ F X⊆Z := by
  obtain ⟨P,Q,V,_,lq,ok⟩ := stabilize a (b:=4) (by decide) ls rs
  let E (w : List α) (A : List (List α)) := separate w Q ∧ blocked F s P Q w [] A []
  have b (w) (hw : w∈D) : 2^d*cnt (words V (2*d)) (E w)≤V.length^(2*d) := by
    by_cases u : separate w Q
    · simpa only [E,u,true_and] using base_jam ok (a.short w hw) u
    · simp [E,u,cnt_const]
  have e : ∃ A∈words V (2*d), ¬∃ w∈D, E w A := by
    apply Classical.byContradiction
    intro no
    have v := cnt_union (words V (2*d)) D E b
    rw [cnt_yes _ (fun A ha => Classical.byContradiction (fun f => no ⟨A,ha,f⟩)),word_len] at v
    have := Nat.le_of_mul_le_mul_right v (Nat.pow_pos ok.pos)
    have := Nat.two_pow_pos d
    omega
  obtain ⟨A,ha,safe⟩ := e
  obtain ⟨la,sa⟩ := word_mem.mp ha
  have fitA := flatten_bound sa ok.short
  rw [la] at fitA
  let Z := uniq (Q++A.flatten)
  refine ⟨Z,uniq_nd _,Nat.le_trans (uniq_len _) (by rw [List.length_append];omega),?_⟩
  intro w hw sep
  have q : separate w Q := fun i hi hq => sep i hi (in_uniq.mpr (List.mem_append_left _ hq))
  have use : ∃ v∈A, deep F s P Q w ([]++A.flatten++[]) v := by
    apply Classical.byContradiction
    intro no
    exact safe ⟨w,hw,q,fun v hv f => no ⟨v,hv,f⟩⟩
  obtain ⟨v,hv,X,nx,sz,hp,hq,rfl,_⟩ := use
  refine ⟨X,nx,sz,fun _ a => hp (List.mem_append_right _ a),?_,fun _ a =>
    in_uniq.mpr (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hv,a⟩))⟩
  intro i hi iz
  apply hq i hi
  rcases List.mem_append.mp (in_uniq.mp iz) with e|e
  · exact List.mem_append_left _ e
  obtain ⟨v,hv,iv⟩ := List.mem_flatten.mp e
  exact List.mem_append_right _ (trim_in.mpr ⟨by simp [e],fun f =>
    (List.mem_append.mp f).elim (ok.free _ (sa hv) i iv) (fun t => sep i t iz)⟩)

end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
