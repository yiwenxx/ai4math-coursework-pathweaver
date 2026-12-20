import PathWeaverFormal.Alternating.Batches.Isolation

/-! Index all sampling choices by a single finite interval. Unused
positions in shorter draws give them the same mass as longer draws. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread IsolatedSamples

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

def unpack (hw : 0<w) (v : Fin (w^r)) : Fin r → Fin w :=
  if h : ∃ u, word r u=v then Classical.choose h else fun _ => ⟨0,hw⟩

theorem unpack_word (hw : 0<w) (v : Fin r → Fin w) : unpack hw (word r v)=v := by
  have h : ∃ u, word r u=word r v := ⟨_,rfl⟩
  rw [unpack,dite_eq_left h]
  exact word_inj _ (Classical.choose_spec h)

def packSize (w h : Nat) := (h+1)*w^(2^h)
def mode (i : Fin (packSize w h)) : Fin (h+1) :=
  (unpair (m:=h+1) (w:=w^(2^h)) i).1
def readAt (hw : 0<w) (j : Fin (h+1)) (p : Fin (w^(2^h))) : Fin (2^j.val) → Fin w :=
  have e : w^(2^h)=w^(2^j.val)*w^(2^h-2^j.val) := by
    rw [←Nat.pow_add,Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by omega))]
  unpack hw (unpair (m:=w^(2^j.val)) (w:=w^(2^h-2^j.val)) (p.cast e)).1

def draw (hw : 0<w) (i : Fin (packSize w h)) : Fin (2^(mode i).val) → Fin w :=
  readAt hw (mode i) (unpair (m:=h+1) (w:=w^(2^h)) i).2

theorem index_row {P : Fin w → Prop} (p : 0<w) (hit : Dense (2^h) P) :
    Dense ((h+1)*8) (fun i : Fin (packSize w h) => Isolated P P (draw p i)) := by
  obtain ⟨j,a⟩ := dyadic p hit
  let X := List.finRange w
  let b := w^(2^h-2^j.val)
  let E (y : Fin (w^(2^j.val))) := Isolated P P (unpack p y)
  have u : Dense 8 E := by
    apply Nat.le_trans a
    apply Nat.mul_le_mul_left
    apply cnt_inject (samples_nodup (List.nodup_finRange w) _) (word (2^j.val))
      (fun _ _ e => word_inj _ e)
    exact fun x _ e => ⟨List.mem_finRange _,by simpa only [E,unpack_word] using e⟩
  have e : w^(2^h)=w^(2^j.val)*b := by
    unfold b
    rw [←Nat.pow_add,Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by omega))]
  let f (x : Fin (w^(2^j.val)*b)) : Fin (packSize w h) := join j (x.cast e.symm)
  let T (x : Fin (w^(2^j.val)*b)) := E (unpair x).1 ∧ True
  have v : Dense 8 T := by
    have t := whole E (fun _ _ => True) u (fun _ => all_dense b (show 0<1 by decide))
    rw [Nat.mul_one] at t
    exact t
  unfold Dense
  unfold packSize
  rw [Nat.mul_assoc (h+1) 8]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.le_trans (Nat.le_of_eq e) v)
  apply Nat.mul_le_mul_left
  apply cnt_inject (List.nodup_finRange _) f (fun x y a =>
    Fin.ext (congrArg (@Fin.val (w^2^h)) (join_inj a).2))
  intro x _ hx
  refine ⟨List.mem_finRange _,?_⟩
  unfold draw mode f
  rw [unpair_join]
  change Isolated P P (readAt p j (x.cast e.symm))
  unfold readAt
  dsimp only
  exact hx.1

end
end Batches
end PathWeaverFormal.Alternating
