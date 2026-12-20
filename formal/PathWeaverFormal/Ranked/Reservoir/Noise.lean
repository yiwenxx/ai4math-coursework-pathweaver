import PathWeaverFormal.Ranked.Reservoir.Switch

/-!
If at every intermediate list at least three quarters of the
population remain available, the chance of sampling only entries
blocked by the joint list is exponentially small. Pair the sample
with a succession of available entries, then read the pairs backwards.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

variable {E : List α → α → Prop} {V H A B C D : List α}

def Down (E : List α → α → Prop) :=
  ∀ {S T : List α} {x : α}, S⊆T → E T x → E S x

def Live (E : List α → α → Prop) (A : List α) : List α → Prop
  | [] => True
  | b::B => E (b::(B++A)) b ∧ Live E A B

def Jam (E : List α → α → Prop) (H A : List α) :=
  ∀ x∈A, ¬E (A++H) x

theorem live_at (dn : Down E) (l : Live E A B) {x : α} (h : x∈B) :
    E A x := by
  induction B with
  | nil => simp at h
  | cons b B ih =>
    obtain ⟨q,u⟩ := l
    rcases List.mem_cons.mp h with rfl|m
    · exact dn (fun _ v => List.mem_cons_of_mem _ (List.mem_append_right _ v)) q
    exact ih u m

theorem live_ext {T : List α} (dn : Down E) (u : ∀ x, x∈A ↔ x∈T) (l : Live E A B) :
    Live E T B := by
  induction B with
  | nil => trivial
  | cons b B ih =>
    exact ⟨dn (fun x v => by simpa only [List.mem_cons,List.mem_append,u] using v) l.1,ih l.2⟩

def Paired (E : List α → α → Prop) (H A B : List α) :=
  Jam E H A ∧ Live E (A++H) B

theorem decode (dn : Down E) (H : List α) : Unique (Paired E H) := by
  have reduce {H : List α} {x y : α} {A B : List α} (p : Paired E H (x::A) (y::B)) :
      Paired E (x::H) A B := by
    have r (v) : v∈(x::A)++H ↔ v∈A++(x::H) := by
      simp only [List.mem_append,List.mem_cons];grind
    exact ⟨fun v hv q => p.1 v (List.mem_cons_of_mem _ hv) (dn (fun i b => (r i).mp b) q),
      live_ext dn r p.2.2⟩
  intro A B C D c p q
  have dis (v) (hv : v∈A) (m : v∈B) := p.1 v hv (live_at (E:=E) dn p.2 m)
  suffices A=C ∧ B=D from ⟨this.1,this.2,dis⟩
  clear dis
  induction c generalizing H with
  | nil => trivial
  | @keep A B C D x y c ih =>
    have := ih _ (reduce p) (reduce q)
    simp [this]
  | @flip A B C D x y c ih =>
    exact False.elim (p.1 x (List.mem_cons_self ..) (dn (fun i h => by
      simp only [List.mem_append,List.mem_cons] at *
      have := c.members i
      simp only [List.mem_append] at this
      grind) q.2.1))

variable {u : Nat}

def Open (E : List α → α → Prop) (V : List α) (u : Nat) :=
  ∀ T : List α, T⊆V → T.length<u →
    3*V.length≤4*cnt V (fun x => E (x::T) x)

theorem supply (ok : Open E V u) (sub : A⊆V) (room : A.length+k≤u) :
    (3*V.length)^k ≤ 4^k*cnt (words V k) (Live E A) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul]
            exact cnt_nonzero (List.mem_cons_self ..) (by trivial : Live E A [])
  | succ k ih =>
    have b : cnt (words V (k+1)) (Live E A) =
        total (words V k) (fun B => cnt V (fun x => Live E A (x::B))) := by
      rw [word_count,count_swap]
    have v : 3*V.length*cnt (words V k) (Live E A) ≤
        4*cnt (words V (k+1)) (Live E A) := by
      rw [b,indicator _ (Live E A),←total_mul,←total_mul]
      apply sum_on
      intro B hB
      obtain ⟨sz,sv⟩ := word_mem.mp hB
      split
      · rename_i l
        simpa [Live,l] using ok (B++A) (List.append_subset.mpr ⟨sv,sub⟩)
          (by rw [List.length_append];omega)
      · simp
    rw [Nat.pow_succ',Nat.pow_succ]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (by omega)))
    rw [Nat.mul_left_comm,Nat.mul_assoc (4^k) 4]
    exact Nat.mul_le_mul_left _ v

theorem jam_ratio (dn : Down E) (ok : Open E V (k+k)) (pos : 0<V.length) :
    3^k*cnt (words V k) (Jam E []) ≤ 2^k*V.length^k := by
  let U := words V k
  have lo : (3*V.length)^k*cnt U (Jam E []) ≤ 4^k*mass U U (Paired E []) := by
    rw [indicator,mass,←total_mul,←total_mul]
    apply sum_on
    intro A ha
    obtain ⟨sz,sv⟩ := word_mem.mp ha
    split
    · rename_i j
      rw [show Paired E [] A=Live E A from funext fun B => propext (by simp [Paired,j])]
      simpa using supply (k:=k) ok sv (by omega)
    · simp
  have hi := capacity V k (decode (E:=E) dn [])
  rw [Nat.mul_pow,Nat.mul_right_comm,show 4=2*2 by decide,Nat.mul_pow,Nat.mul_assoc (2^k)] at lo
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n:=k))
  apply Nat.le_trans lo
  rw [Nat.mul_assoc (2^k)]
  exact Nat.mul_le_mul_left _ hi

theorem jam_bound (dn : Down E) (ok : Open E V (2*d+2*d)) (pos : 0<V.length) :
    2^d*cnt (words V (2*d)) (Jam E []) ≤ V.length^(2*d) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2*d))
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.succ_mul 2 d, Nat.pow_mul]
  apply Nat.le_trans _ (jam_ratio (E:=E) dn ok pos)
  rw [Nat.pow_mul 3]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
