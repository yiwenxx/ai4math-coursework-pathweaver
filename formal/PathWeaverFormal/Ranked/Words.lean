import PathWeaverFormal.CompactSelector

/-!
Sampling ordered lists with replacement. Splitting positions by a fixed
mask gives two independent ordered samples, including when a value repeats.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

def words (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => xs.flatMap fun a => (words xs n).map (a :: ·)

theorem word_sum (xs : List α) (d : Nat) (f : List α → Nat) :
    total (words xs (d+1)) f =
      total xs (fun a => total (words xs d) (fun w => f (a::w))) := by
  rw [words]
  generalize words xs d = ys
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have plus (u v : List (List α)) : total (u++v) f=total u f+total v f := by simp [total]
    rw [List.flatMap_cons,plus,total_cons,ih]
    simp [total,Function.comp_def]

theorem word_zs (xs : List α) (d : Nat) (f : List α → Int) :
    zs (words xs (d+1)) f =
      zs xs (fun a => zs (words xs d) (fun w => f (a::w))) := by
  rw [words]
  generalize words xs d = ys
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have plus (u v : List (List α)) : zs (u++v) f=zs u f+zs v f := by simp [zs]
    rw [List.flatMap_cons,plus,zs_cons,ih]
    simp [zs,Function.comp_def]

theorem word_len (xs : List α) (d : Nat) : (words xs d).length=xs.length^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := word_sum xs d (fun _ => 1)
    simpa only [total_const,Nat.mul_one,ih,Nat.pow_succ'] using h

theorem word_mem {xs : List α} {w : List α} : w ∈ words xs d ↔ w.length=d ∧ w ⊆ xs := by
  induction d generalizing w with
  | zero => simp [words];grind
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons x w =>
      simp [words,ih,List.cons_subset]
      grind

def cut : List Bool → List α → List α × List α
  | true :: u, a :: v => (a :: (cut u v).1,(cut u v).2)
  | false :: u, a :: v => ((cut u v).1,a :: (cut u v).2)
  | _, _ => ([],[])

def takeN : List Bool → Nat
  | true :: u => takeN u+1
  | false :: u => takeN u
  | [] => 0
def passN : List Bool → Nat
  | true :: u => passN u
  | false :: u => passN u+1
  | [] => 0

theorem split_len (u : List Bool) : takeN u+passN u=u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp only [takeN,passN,List.length_cons] <;> omega

theorem cut_first {w : List α} {u : List Bool} (e : u.length=w.length) :
    (cut u w).1.length=takeN u := by
  induction u generalizing w with
  | nil => cases w <;> rfl
  | cons a u ih =>
    cases w with
    | nil => simp at e
    | cons b w =>
      cases a <;> simp [cut,takeN,ih (by simpa using e : u.length=w.length)]

theorem cut_cover {w : List α} {u : List Bool} (e : u.length=w.length) (x : α) :
    x∈w ↔ x∈(cut u w).1 ∨ x∈(cut u w).2 := by
  induction u generalizing w with
  | nil => cases w <;> simp_all [cut]
  | cons a u ih =>
    cases w with
    | nil => simp at e
    | cons b w =>
      have := ih (by simpa using e : u.length=w.length)
      cases a <;> simp only [cut,List.mem_cons] <;> grind

theorem cut_total (xs : List α) (u : List Bool) (f : List α → List α → Nat) :
    total (words xs u.length) (fun w => f (cut u w).1 (cut u w).2) =
      total (words xs (takeN u)) (fun a => total (words xs (passN u)) (f a)) := by
  induction u generalizing f with
  | nil => simp [words,takeN,passN,cut,total]
  | cons h u ih =>
    rw [List.length_cons,word_sum]
    cases h with
    | true =>
      rw [takeN,passN,word_sum]
      exact sum_eq _ _ _ (fun a _ => ih (fun x => f (a::x)))
    | false =>
      rw [takeN,passN]
      simp only [cut,word_sum]
      rw [sum_swap (words xs (takeN u)) xs]
      exact sum_eq _ _ _ (fun b _ => ih (fun x y => f x (b::y)))

def masks (l : Nat) := words [true,false] l
theorem mask_len {u : List Bool} (h : u∈masks l) : u.length=l := (word_mem.mp h).1

theorem masks_sum (W l : Nat) :
    total (masks l) (fun u => W^passN u)=(W+1)^l := by
  induction l with
  | zero => simp [masks,words,passN,total]
  | succ l ih =>
    unfold masks at *
    rw [word_sum,total_cons,total_cons]
    simp only [passN,Nat.pow_succ',total_mul,ih]
    change (W+1)^l + (W*(W+1)^l+0) = _
    rw [Nat.succ_mul];omega

theorem small_sum (sm : 2*s≤W) (h : l≤s) :
    (W+1)^l≤2*W^l := by
  by_cases p : s=0
  · rw [show l=0 by omega];simp
  have step (j : Nat) (u : j≤s) : s*(W+1)^j ≤ (s+j)*W^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      apply Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm)
      apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
      rw [Nat.mul_right_comm,show s+(j+1)=s+j+1 by omega,Nat.mul_comm _ W,
        ← Nat.mul_assoc,Nat.mul_succ,Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<s)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (step l h) (Nat.mul_le_mul_right _ (by omega))

theorem word_count (xs : List α) (d : Nat) (P : List α → Prop) :
    cnt (words xs (d+1)) P=total xs (fun a => cnt (words xs d) (fun w => P (a::w))) := by
  simp only [indicator,word_sum]

theorem by_masks (xs : List α) (P : List α → Prop) (Q : List α → List α → Prop)
    (sm : 2*s≤W) (pos : 0<W) (sz : l≤s)
    (det : ∀ w, w.length=l → P w → ∃ u ∈ masks l, Q (cut u w).1 (cut u w).2)
    (rate : ∀ i j : Nat, i+j=l →
      2*W^i*K*total (words xs i) (fun a => cnt (words xs j) (Q a)) ≤ xs.length^l) :
    K*cnt (words xs l) P ≤ xs.length^l := by
  let Q' (w : List α) (u : List Bool) := Q (cut u w).1 (cut u w).2
  have c : cnt (words xs l) P ≤ total (masks l) (fun u => cnt (words xs l) (fun w => Q' w u)) := by
    rw [←count_swap _ _ Q',indicator _ P]
    apply sum_on
    intro w hw
    split
    · rename_i p
      obtain ⟨u,a,b⟩ := det w (word_mem.mp hw).1 p
      exact cnt_nonzero a b
    · exact Nat.zero_le _
  have a : total (masks l) (fun u => (2*W^l*K)*cnt (words xs l) (fun w => Q' w u)) ≤
      total (masks l) (fun u => xs.length^l*W^passN u) := by
    apply sum_on
    intro u hu
    have len := mask_len hu
    have r := rate _ _ ((split_len u).trans len)
    have b : cnt (words xs l) (fun w => Q' w u) =
        total (words xs (takeN u)) (fun x => cnt (words xs (passN u)) (Q x)) := by
      rw [←len]
      simp only [indicator,Q']
      exact cut_total _ _ (fun x y => if Q x y then 1 else 0)
    rw [b,← (split_len u).trans len,Nat.pow_add W]
    rw [← (split_len u).trans len] at r
    apply Nat.le_trans _ (Nat.mul_le_mul_right (W^passN u) r)
    exact Nat.le_of_eq (by ac_rfl)
  rw [total_mul,total_mul,masks_sum] at a
  have u := Nat.le_trans (Nat.mul_le_mul_left (2*W^l*K) c) a
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<2) (Nat.pow_pos pos (n:=l)))
  rw [← Nat.mul_assoc]
  exact Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul_left _ (small_sum sm sz))
    (Nat.le_of_eq (Nat.mul_comm ..)))

end PathWeaverFormal.Ranked
