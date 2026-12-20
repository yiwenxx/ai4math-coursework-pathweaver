import PathWeaverFormal.Ranked.Reservoir.Exposure

/-!
The right row has prescribed size. Count repeated draws by their
expected number, then keep the required positions and truncate.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

def uniq : List α → List α
  | [] => []
  | x::u => if x∈u then uniq u else x::uniq u

theorem in_uniq {x : α} {u : List α} : x∈uniq u ↔ x∈u := by
  induction u with
  | nil => simp [uniq]
  | cons a u ih =>
    rw [uniq]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem uniq_nd (u : List α) : (uniq u).Nodup := by
  induction u with
  | nil => simp [uniq]
  | cons a u ih =>
    rw [uniq]
    split <;> simp_all [List.nodup_cons,in_uniq]

theorem uniq_len (u : List α) : (uniq u).length≤u.length :=
  List.Nodup.length_le_of_subset (uniq_nd u) (fun _ h => in_uniq.mp h)

def loss (u : List α) := u.length-(uniq u).length

theorem loss_cons (x : α) (u : List α) :
    loss (x::u)=loss u+if x∈u then 1 else 0 := by
  have := uniq_len u
  unfold loss
  rw [uniq]
  by_cases h : x∈u <;> simp only [h,ite_true,ite_false,List.length_cons] <;> omega

theorem repeats {U : List α} (nd : U.Nodup) (r : Nat) :
    U.length*total (words U r) loss≤r*r*U.length^r := by
  induction r with
  | zero => simp [words,total,loss,uniq]
  | succ r ih =>
    rw [word_sum,sum_swap U (words U r) (fun x u => loss (x::u))]
    have h (u) (hu : u∈words U r) :
        total U (fun x => loss (x::u)) ≤ U.length*loss u+r := by
      simp only [loss_cons,total_add,total_const]
      apply Nat.add_le_add_left
      have a := List.Nodup.length_le_of_subset (nodup_pick (· ∈ u) nd)
        (l₂:=u) (fun _ h => (picked.mp h).2)
      rw [length_pick,indicator,(word_mem.mp hu).1] at a
      apply Nat.le_trans _ a
      apply sum_on
      intro x _
      by_cases e : x∈u <;> simp [e]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (sum_on _ _ _ h))
    rw [total_add,total_mul,total_const,word_len]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _))
    rw [Nat.mul_comm (U.length^r) r,←Nat.add_mul,Nat.mul_left_comm,← Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by rw [Nat.succ_mul,Nat.mul_succ];omega)

theorem enough {U : List α} (nd : U.Nodup) (pz : 0<z) (space : 16*z≤U.length) :
    4*cnt (words U (2*z)) (fun Y => (uniq Y).length<z) ≤ U.length^(2*z) := by
  let bad (Y : List α) := (uniq Y).length<z
  have e : z*cnt (words U (2*z)) bad ≤ total (words U (2*z)) loss := by
    rw [indicator,←total_mul]
    apply sum_on
    intro Y h
    split
    · rename_i u
      unfold bad at u
      rw [Nat.mul_one,loss,(word_mem.mp h).1]
      omega
    · simp
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<U.length) pz)
  rw [Nat.mul_assoc,Nat.mul_left_comm z,←Nat.mul_assoc U.length,Nat.mul_comm U.length 4,
    Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.mul_le_mul_left _ e) (repeats nd _)))
  rw [←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ space)
  rw [show 16=4*2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem fit (A B : List α) (h : A.length≤s) (u : s≤(uniq B).length) :
    ∃ X : List α, X.Nodup ∧ X.length=s ∧ A⊆X ∧ X⊆A++B := by
  let a := uniq A
  let b := trim a (uniq B)
  have na := uniq_nd A
  have nb : b.Nodup := nodup_pick _ (uniq_nd B)
  have nd : (a++b).Nodup := List.nodup_append.mpr ⟨na,nb,by
    intro x hx y hy e
    exact (trim_in.mp hy).2 (e ▸ hx)⟩
  have l : a.length≤s := Nat.le_trans (uniq_len _) h
  have p : s≤(a++b).length := by
    apply Nat.le_trans u
    apply List.Nodup.length_le_of_subset (uniq_nd B)
    intro i hi
    by_cases w : i∈a
    · exact List.mem_append_left _ w
    exact List.mem_append_right _ (trim_in.mpr ⟨hi,w⟩)
  refine ⟨(a++b).take s,nd.sublist (List.take_sublist ..),?_,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left p]
  · intro i hi
    rw [List.take_append,List.take_of_length_le l]
    exact List.mem_append_left _ (in_uniq.mpr hi)
  · intro i hi
    rcases List.mem_append.mp (List.take_subset s (a++b) hi) with h|h
    · exact List.mem_append_left _ (in_uniq.mp h)
    · exact List.mem_append_right _ (in_uniq.mp (trim_in.mp h).1)

end
end PathWeaverFormal.Ranked.Reservoir
