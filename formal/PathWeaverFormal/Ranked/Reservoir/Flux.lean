import PathWeaverFormal.Ranked.Reservoir.PaddingNoise

/-!
Average over the padding before estimating the loss at a given step.
This only requires a tail bound for each fixed prefix of pairs.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

variable {F : List α → List α} {P Q w H U : List α} {V D : List (List α)}

variable {j : Nat}

def traffic (F : List α → List α) (s : Nat) (P Q w : List α)
    (U : List α) (V : List (List α)) (k r j : Nat) :=
  total (words U r) (fun Y => mass (words V k) (words V j)
    (Paired (avail F s P Q w Y) []))

theorem stopped (F : List α → List α) (s : Nat) (P Q w : List α) (U : List α)
    (V : List (List α)) (k r : Nat) :
    2^k*traffic F s P Q w U V k r k ≤ U.length^r*(V.length^k*V.length^k) := by
  rw [traffic,←total_mul,←word_len U,←total_const]
  exact sum_on _ _ _ (fun Y _ => capacity V k (decode (E:=avail F s P Q w Y) down []))

theorem start (F : List α → List α) (s : Nat) (P Q w : List α) (U : List α)
    (V : List (List α)) (k r : Nat) :
    traffic F s P Q w U V k r 0 = mass (words V k) (words U r) (blocked F s P Q w []) := by
  rw [mass_swap,traffic,mass]
  apply sum_eq
  intro Y _
  rw [mass,indicator (words V k)]
  apply sum_eq
  intro A _
  rw [words,cnt_cons,show cnt ([] : List (List (List α))) _=0 from rfl]
  simp only [Paired,Live,and_true,Jam,avail,blocked,List.append_nil,List.nil_append,Nat.zero_add]
  congr 1

theorem flow (ok : Robust F s K L 8 P Q V) (nd : U.Nodup) (rate : 16*r*s≤U.length)
    (sw : w.length≤L) (fr : separate w Q)
    (space : (k+j)*L+(k+4)≤K) :
    2^(k+4)*(3*V.length*traffic F s P Q w U V k r j) ≤
    2^(k+4)*(4*traffic F s P Q w U V k r (j+1)) +
      3*V.length*(U.length^r*(V.length^k*V.length^j)) := by
  let U' := words U r
  let A' := words V k
  let B' := words V j
  let R (A B : List (List α)) (Y : List α) := Paired (avail F s P Q w Y) [] A B
  let S (A B : List (List α)) := spoiled F s P Q w (B++A).flatten V
  let trial (A B : List (List α)) (Y : List α) := cnt V (fun v => R A (v::B) Y)
  have next : traffic F s P Q w U V k r (j+1)=
      total U' (fun Y => total A' (fun A => total B' (fun B => trial A B Y))) := by
    apply sum_eq
    intro Y _
    apply sum_eq
    intro A _
    rw [word_count,count_swap]
  have cost (A) (_ha : A∈A') (B) (_hb : B∈B') (Y) (_ : Y∈U') :
      3*V.length*(if R A B Y then 1 else 0) ≤
        4*trial A B Y+3*V.length*(if S A B Y then 1 else 0) := by
    by_cases h : R A B Y
    · rw [ite_eq_left h,Nat.mul_one]
      by_cases b : S A B Y
      · rw [ite_eq_left b,Nat.mul_one];omega
      have e := Nat.le_of_not_gt b
      have u := cnt_neg V (deep F s P Q w ((B++A).flatten++Y))
      have c : cnt V (deep F s P Q w ((B++A).flatten++Y)) ≤ trial A B Y := by
        apply cnt_mono
        intro x _ a
        refine ⟨h.1,?_,h.2⟩
        rw [List.append_nil]
        exact self a
      omega
    · simp [h]
  let error := total U' (fun Y => total A' (fun A => cnt B' (fun B => S A B Y)))
  have err : 2^(k+4)*error ≤ U.length^r*(V.length^k*V.length^j) := by
    rw [show error=total A' (fun A => total B' (fun B => cnt U' (S A B))) by
      unfold error
      rw [sum_swap]
      apply sum_eq
      intro A _
      rw [count_swap]]
    rw [←total_mul,←word_len V k,←word_len V j,Nat.mul_comm, Nat.mul_assoc,←total_const]
    apply sum_on
    intro A hA
    rw [←total_mul,←total_const]
    apply sum_on
    intro B hB
    obtain ⟨a,x⟩ := word_mem.mp hA
    obtain ⟨b,y⟩ := word_mem.mp hB
    apply spoil_few ok nd rate sw fr
    apply Nat.le_trans _ space
    apply Nat.add_le_add_right
    apply Nat.le_trans (flatten_bound (List.append_subset.mpr ⟨y,x⟩) ok.short)
    rw [List.length_append,a,b,Nat.add_comm];exact Nat.le_refl _
  have raw : 3*V.length*traffic F s P Q w U V k r j ≤
      4*traffic F s P Q w U V k r (j+1) + 3*V.length*error := by
    rw [next]
    simp only [traffic,mass,error,indicator,←total_mul,←total_add]
    apply sum_on
    intro Y hY
    apply sum_on
    intro A hA
    apply sum_on
    exact fun B hB => cost A hA B hB Y hY
  apply Nat.le_trans (Nat.mul_le_mul_left _ raw)
  rw [Nat.mul_add,Nat.mul_left_comm (2^(k+4)) (3*V.length)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ err) _

end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
