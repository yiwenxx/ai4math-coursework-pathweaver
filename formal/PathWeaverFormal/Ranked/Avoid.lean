import PathWeaverFormal.Ranked.Bias

/-!
If the family stays large under any t additional zero constraints, a
short random list is very unlikely to kill the family. At each failure
we may remove an entire group of coordinates with a large parity bias.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

def separate (w Q : List α) := ∀ a ∈ w, a ∉ Q

noncomputable def zeros (A : List (Row n)) (u : List (Fin n)) :=
  pick A (fun x => off x u)

theorem zeros_in {A : List (Row n)} {u : List (Fin n)} {x : Row n} :
    x ∈ zeros A u ↔ x∈A ∧ off x u := picked

theorem zeros_append (A : List (Row n)) (u v : List (Fin n)) :
    zeros (zeros A u) v=zeros A (u++v) := by
  unfold zeros pick
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [off,List.mem_append]
  grind

def stable (A : List (Row n)) (Q : List (Fin n)) (s t : Nat) :=
  ∀ w : List (Fin n), w.length≤t → separate w Q →
    2^n ≤ 2^(4*s)*(zeros A w).length

theorem stable_start {A : List (Row n)} {Q : List (Fin n)} (st : stable A Q s t) :
    2^n ≤ 2^(4*s)*A.length := by
  have a := st [] (Nat.zero_le _) (by simp [separate])
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (List.length_filter_le _ _))

theorem stable_next {A : List (Row n)} {Q w : List (Fin n)} (st : stable A Q s t)
    (h : w.length≤t) (sep : separate w Q) : stable (zeros A w) Q s (t-w.length) := by
  intro v l u
  rw [zeros_append]
  apply st
  · rw [List.length_append];omega
  · intro a ha
    rcases List.mem_append.mp ha with hx|hx
    · exact sep a hx
    · exact u a hx

def failed (A : List (Row n)) (Q w : List (Fin n)) := separate w Q ∧ miss A w

theorem avoidance {A : List (Row n)} {Q : List (Fin n)} {H : Nat}
    (pn : 0<n) (pw : 0<W) (pk : 0<K) (sz : l≤s) (sl : 2*s≤W)
    (rate : H^2 * (4*s) * 16 ≤ n) (enough : 2*(2*W*K)*W^2 ≤ H)
    (nd : A.Nodup) (st : stable A Q s t) :
    K^t * cnt (words (ind n) l) (failed A Q) ≤ n^l := by
  induction t using Nat.strongRecOn generalizing A l with
  | ind t ih =>
    by_cases z : t=0
    · rw [z,Nat.pow_zero,Nat.one_mul]
      exact Nat.le_trans (cnt_le ..) (by simp [word_len,ind_len])
    let P (u : List (Fin n)) := large A W u ∧ separate u Q
    let R (u : List (Fin n)) (v : List (Fin n)) := P u ∧ failed (zeros A u) Q v
    have mass := stable_start st
    have pos : 0<A.length := Nat.pos_of_ne_zero (fun e => by
      rw [e,Nat.mul_zero] at mass;have := Nat.two_pow_pos n;omega)
    apply Nat.le_trans _ (Nat.le_of_eq (congrArg (·^l) (ind_len n)))
    apply by_masks _ _ R sl pw sz
    · intro w e h
      obtain ⟨u,h1,h2⟩ := detects pos pw (small_sum sl (by omega)) h.2
      have len := mask_len h1
      have a (i : Fin n) := cut_cover (w:=w) len i
      rw [←e]
      refine ⟨u,h1,⟨h2,?_⟩,?_,?_⟩
      · exact fun i hi => h.1 i ((a i).mpr (Or.inl hi))
      · exact fun i hi => h.1 i ((a i).mpr (Or.inr hi))
      · intro x hx v
        obtain ⟨m,l⟩ := zeros_in.mp hx
        apply h.2 x m
        intro i hi
        exact ((a i).mp hi).elim (l i) (v i)
    intro i j e
    let U := words (ind n) i
    let V := words (ind n) j
    by_cases zi : i=0
    · subst i
      simp [R,P,words,total,cnt_const,large]
    have f : (2*W*K)^i*cnt U P ≤ n^i :=
      Nat.le_trans (Nat.mul_le_mul_left _ (cnt_mono (fun _ _ h => h.1)))
        (few_biased pn nd mass rate enough (by omega))
    have tail : K^(t-i)*total U (fun u => cnt V (R u)) ≤ cnt U P*n^j := by
      rw [←total_mul,indicator _ P,Nat.mul_comm _ (n^j),←total_mul]
      apply sum_on
      intro u hu
      have len := (word_mem.mp hu).1
      by_cases p : P u
      · rw [ite_eq_left p,Nat.mul_one]
        simp only [R,p,true_and]
        by_cases it : i≤t
        · have st' := stable_next st (by omega : u.length≤t) p.2
          rw [len] at st'
          exact ih _ (by omega : t-i<t) (by omega : j≤s) (nodup_pick _ nd) st'
        · rw [show t-i=0 by omega,Nat.pow_zero,Nat.one_mul]
          exact Nat.le_trans (cnt_le ..) (by simp [V,word_len,ind_len])
      · simp [R,p,cnt_const]
    rw [ind_len,← e,Nat.pow_add]
    have pow : 2*W^i*K^t ≤ (2*W*K)^i * K^(t-i) := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc _ (K^i),←Nat.pow_add]
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤i))
      · exact Nat.pow_le_pow_right pk (by omega)
    apply Nat.le_trans (Nat.mul_le_mul_right _ pow)
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ tail)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ f

end PathWeaverFormal.Ranked
