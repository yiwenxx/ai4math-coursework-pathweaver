import PathWeaverFormal.Ranked.Reservoir.Robust

/-!
A fixed padding list may destroy too many live witnesses.
Whenever it does, at least one eighth of the candidate labels
provides a witness hit by some as yet unexposed padding entry.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

variable {F : List α → List α} {P Q w H U : List α} {V D : List (List α)}

variable {Y X v : List α}

def spoiled (F : List α → List α) (s : Nat) (P Q w H : List α)
    (V : List (List α)) (Y : List α) :=
  V.length < 4*cnt V (fun v => ¬deep F s P Q w (H++Y) v)

theorem spoil_eq {Y' : List α} (e : ∀ x, x∈Y ↔ x∈Y') :
    spoiled F s P Q w H V Y ↔ spoiled F s P Q w H V Y' := by
  have r (x) : x∈H++Y ↔ x∈H++Y' := by simp [e]
  unfold spoiled
  simp only [deep_eq (F:=F) (s:=s) (P:=P) (Q:=Q) (w:=w) r]

theorem spoil_head {x : α} (f : spoiled F s P Q w H V (x::Y)) :
    spoiled F s P Q w (H++[x]) V Y := by
  simpa only [spoiled,List.append_assoc,List.singleton_append] using f

theorem touches (h : RowOK F s (P++w) (Q++trim (P++w) H) v X)
    (fail : ¬deep F s P Q w (H++Y) v) : 0<cnt Y (· ∈ X) := by
  obtain ⟨nd,e,p,q,f,r⟩ := h
  apply Classical.byContradiction
  intro no
  refine fail ⟨X,nd,e,p,?_,f,r⟩
  intro i hi a
  rcases List.mem_append.mp a with l|l
  · exact q i hi (List.mem_append_left _ l)
  obtain ⟨b,c⟩ := trim_in.mp l
  rcases List.mem_append.mp b with z|z
  · exact q i hi (List.mem_append_right _ (trim_in.mpr ⟨z,c⟩))
  exact no (cnt_nonzero z hi)

theorem hit_count (nd : U.Nodup) (rate : 16*r*s≤U.length) (X : List α) (sz : X.length=s)
    (E : List α → Prop) (sym : ∀ Y Z, (∀ a, a∈Y ↔ a∈Z) → (E Y ↔ E Z))
    (step : ∀ x∈U, 2^t*cnt (words U (r-1)) (fun Y => E (x::Y))≤U.length^(r-1)) :
    16*2^t*total (words U r) (fun Y => cnt Y (· ∈ X)*(if E Y then 1 else 0)) ≤ U.length^r := by
  have a := List.Nodup.length_le_of_subset (nodup_pick (· ∈ X) nd)
    (l₂:=X) (fun _ h => (picked.mp h).2)
  rw [length_pick,sz] at a
  cases r with
  | zero => simp [words,total,cnt]
  | succ r =>
    rw [Nat.add_sub_cancel] at step
    have h := marked U (· ∈ X) (fun Y => if E Y then 1 else 0)
      (fun u v e => by simp [sym u v e]) (K:=2^t) (r:=r) (B:=U.length^r)
      (fun x hx _ => by simpa only [indicator] using step x hx)
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.pow_succ',← Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _ a) rate)

theorem spoil_few (ok : Robust F s K L 8 P Q V) (nd : U.Nodup)
    (rate : 16*r*s≤U.length) (sw : w.length≤L) (fr : separate w Q)
    (space : H.length+t≤K) :
    2^t*cnt (words U r) (spoiled F s P Q w H V) ≤ U.length^r := by
  induction t generalizing H r with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,←word_len]
    exact cnt_le ..
  | succ t ih =>
    let E := spoiled F s P Q w H V
    let J (Y : List α) (v : List α) := E Y ∧ deep F s P Q w H v ∧ ¬deep F s P Q w (H++Y) v
    have each (v) (_ : v∈V) : 16*2^t*cnt (words U r) (fun Y => J Y v) ≤ U.length^r := by
      by_cases live : deep F s P Q w H v
      · obtain ⟨X,x⟩ := live
        have step (a) (_ : a∈U) :
            2^t*cnt (words U (r-1)) (fun Y => E (a::Y)) ≤ U.length^(r-1) := by
          apply Nat.le_trans _ (ih (H:=H++[a]) (r:=r-1)
            (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              (Nat.sub_le _ _))) rate) (by simp;omega))
          exact Nat.mul_le_mul_left _ (cnt_mono (fun _ _ e => spoil_head e))
        apply Nat.le_trans _ (hit_count nd rate X x.2.1 E (fun _ _ e => spoil_eq e) step)
        rw [indicator]
        apply Nat.mul_le_mul_left
        apply sum_on
        intro Y _
        split
        · rename_i f
          rw [ite_eq_left f.1,Nat.mul_one]
          exact touches x f.2.2
        · exact Nat.zero_le _
      · simp [J,live,cnt_const]
    have lo : V.length*cnt (words U r) E ≤ 8*mass (words U r) V J := by
      rw [indicator,mass,←total_mul,←total_mul]
      apply sum_on
      intro Y _
      split
      · rename_i a
        have b := ok.rich w H sw fr (by omega)
        have c := cnt_or V (fun v => ¬deep F s P Q w H v) (J Y)
        have u := cnt_mono (xs:=V) (P:=fun v => ¬deep F s P Q w (H++Y) v)
          (Q:=fun v => ¬deep F s P Q w H v ∨ J Y v) (fun v _ h => by
            by_cases m : deep F s P Q w H v
            · exact Or.inr ⟨a,m,h⟩
            · exact Or.inl m)
        change V.length < 4*cnt V (fun v => ¬deep F s P Q w (H++Y) v) at a
        rw [Nat.mul_one]
        omega
      · simp
    rw [mass_swap] at lo
    have hi := sum_on _ _ _ each
    rw [total_mul,total_const] at hi
    apply Nat.le_of_mul_le_mul_left _ ok.pos
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ lo)
    rw [←Nat.mul_assoc,Nat.pow_succ,Nat.mul_assoc (2^t) 2 8,Nat.mul_comm (2^t)]
    exact hi

end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
