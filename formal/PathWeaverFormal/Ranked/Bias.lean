import PathWeaverFormal.Ranked.Parity

/-!
The mean squared bias of an ordered list of j independent coordinates is
the j-th moment of the inner product of two words in the family.  This
uses a signed sum. We only take absolute values after the exact identity.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

def vec (x : Row n) : Point n := fun i => -sg x i
def ind (n : Nat) := List.finRange n

theorem ind_len (n : Nat) : (ind n).length=n := List.length_finRange
theorem sign_len (n : Nat) : (signs n).length=2^n := by simp [signs,length_samples]
theorem sign_in (x : Row n) : x ∈ signs n := by
  apply mem_samples.mpr
  intro i
  cases x i <;> simp
theorem sign_nd (n : Nat) : (signs n).Nodup := samples_nodup (by decide) n

theorem vec_norm (x : Row n) : norm (vec x)=n := by
  have h (i : Fin n) : sq (vec x i)=1 := by cases hx : x i <;> simp [vec,sg,hx,sq]
  simp [norm,h,total_const]

private theorem pair_power (x y : Row n) (j : Nat) :
    zs (words (ind n) j) (fun w => parity x w * parity y w) = dot (vec x) y ^ j := by
  induction j with
  | zero => simp [words,parity,zs]
  | succ j ih =>
    rw [word_zs,Int.pow_succ']
    have e (a : Fin n) (w : List (Fin n)) :
        parity x (a::w)*parity y (a::w) =
          term (vec x) y a * (parity x w*parity y w) := by
      have q : term (vec x) y a=sg x a*sg y a := by cases h : y a <;> simp [vec,sg,term,h]
      rw [parity,parity,q];ac_rfl
    simp only [e,zs_mul,ih]
    exact zs_right _ _ _

theorem square_id (A : List (Row n)) (j : Nat) :
    (total (words (ind n) j) (fun w => sq (bias A w)):Int) =
      zs A (fun x => zs A (fun y => dot (vec x) y ^ j)) := by
  have e (w : List (Fin n)) :
      (sq (bias A w) : Int)=zs A (fun x => zs A (fun y => parity x w * parity y w)) := by
    rw [sq_cast,bias]
    simp only [zs_mul,zs_right]
  rw [← zs_cast]
  simp only [e]
  rw [zs_comm]
  apply zs_congr
  intro x _
  rw [zs_comm]
  exact zs_congr (fun y _ => pair_power _ _ _)

theorem signed_moment (x : Row n) (k : Nat) :
    total (signs n) (fun y => amp (vec x) y^k) ≤ (4*k*n)^k * 2^n := by
  induction k with
  | zero => simp [total_const,sign_len]
  | succ k ih =>
    apply Nat.le_trans (moment _ _)
    rw [vec_norm,Nat.pow_succ, Nat.mul_right_comm _ (4*(k+1)*n)]
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul
    · exact Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (by omega)) _))
    · exact Nat.mul_le_mul_right _ (by omega)

theorem total_sub {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (f : α → Nat) : total xs f ≤ total ys f := by
  have app (u v : List α) : total (u++v) f=total u f+total v f := by simp [total]
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    have s : xs ⊆ u++v := by
      intro x h
      have m := sub (List.mem_cons_of_mem a h)
      simp only [List.mem_append,List.mem_cons] at m ⊢
      grind
    have := ih n s
    rw [app] at this
    rw [total_cons,app,total_cons];omega

theorem whole {A : List (Row n)} (nd : A.Nodup) (f : Row n → Nat) :
    total A f ≤ total (signs n) f := total_sub nd (fun x _ => sign_in x) _

private theorem regular_bound {A : List (Row n)} {H : Nat}
    (nd : A.Nodup) (mass : 2^n ≤ 2^(4*s)*A.length)
    (rate : H^2 * (4*s) * 16 ≤ n) (x : Row n) :
    total A (fun y => (H*(dot (vec x) y).natAbs)^(2*s)) ≤ n^(2*s) * A.length := by
  have e (y : Row n) :
      (H*(dot (vec x) y).natAbs)^(2*s) = H^(2*s) * amp (vec x) y^s := by
    rw [Nat.mul_pow,Nat.pow_mul (dot (vec x) y).natAbs 2 s,Nat.pow_two];rfl
  simp only [e,total_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (whole nd _) (signed_moment x s)))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mass))
  rw [Nat.pow_mul H,Nat.pow_mul 2,Nat.pow_mul n,←Nat.mul_assoc,←Nat.mul_assoc,
    ←Nat.mul_pow,←Nat.mul_pow]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  apply Nat.le_trans (m:=H^2*(4*s)*16*n)
  · exact Nat.le_of_eq (by rw [show 16=2^4 by decide];ac_rfl)
  · rw [Nat.pow_two n]
    exact Nat.mul_le_mul_right _ rate

private theorem interpolate (x n : Nat) (j m : Nat) (lo : j≤m) :
    n^m*x^j ≤ n^m*n^j+n^j*x^m := by
  by_cases h : x≤n
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) (Nat.le_add_right ..)
  · apply Nat.le_trans _ (Nat.le_add_left ..)
    rw [show m=j+(m-j) by omega,Nat.pow_add,Nat.pow_add]
    apply Nat.le_trans (m:=n^j*x^(m-j)*x^j)
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    · exact Nat.le_of_eq (by ac_rfl)

theorem row_bound {A : List (Row n)} {H : Nat} (pn : 0<n)
    (nd : A.Nodup) (mass : 2^n ≤ 2^(4*s)*A.length)
    (rate : H^2 * (4*s) * 16 ≤ n) (sm : j≤s) (x : Row n) :
    H^j * total A (fun y => (dot (vec x) y).natAbs^j) ≤ 2*n^j * A.length := by
  let f := fun y => H*(dot (vec x) y).natAbs
  have h := total_mono A (fun y => interpolate (f y) n j (2*s) (by omega))
  rw [total_mul,total_add,total_const,total_mul] at h
  have u := regular_bound nd mass rate x
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pn (n:=2*s))
  have eq (y : Row n) : f y^j=H^j*(dot (vec x) y).natAbs^j := Nat.mul_pow ..
  simp only [eq,total_mul] at h
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _)
  exact Nat.le_of_eq (by rw [Nat.mul_assoc 2,Nat.two_mul (n^j*A.length),Nat.mul_add];ac_rfl)

theorem mix {A : List (Row n)} {H : Nat} (pn : 0<n)
    (nd : A.Nodup) (mass : 2^n ≤ 2^(4*s)*A.length)
    (rate : H^2 * (4*s) * 16 ≤ n) (sm : j≤s) :
    H^j * total (words (ind n) j) (fun w => sq (bias A w)) ≤
      2*n^j * (A.length * A.length) := by
  have h : total (words (ind n) j) (fun w => sq (bias A w)) ≤
      total A (fun x => total A (fun y => (dot (vec x) y).natAbs^j)) := by
    apply Int.ofNat_le.mp
    rw [square_id,← zs_cast]
    apply zs_le
    intro x
    rw [←zs_cast]
    apply zs_le
    intro y
    rw [← Int.natAbs_pow]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [←total_mul]
  apply Nat.le_trans (total_mono _ (row_bound pn nd mass rate sm))
  rw [total_const]
  exact Nat.le_of_eq (by ac_rfl)

theorem few_biased {A : List (Row n)} {H M : Nat} (pn : 0<n)
    (nd : A.Nodup) (mass : 2^n ≤ 2^(4*s)*A.length)
    (rate : H^2 * (4*s) * 16 ≤ n) (enough : 2*M*W^2 ≤ H) (sm : j≤s) :
    M^j * cnt (words (ind n) j) (large A W) ≤ n^j := by
  by_cases zero : j=0
  · rw [zero];simp [words,cnt,large]
  have pos : 0<A.length := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.mul_zero] at mass;have := Nat.two_pow_pos n;omega)
  let X := words (ind n) j
  let C := A.length*A.length
  have v : C * cnt X (large A W) ≤
      W^(2*j) * total X (fun w => sq (bias A w)) := by
    rw [indicator,←total_mul,←total_mul]
    apply sum_on
    intro w hw
    split
    · rename_i b
      have c := b.2
      rw [(word_mem.mp hw).1] at c
      rw [Nat.mul_one,Nat.mul_comm 2 j,Nat.pow_mul,Nat.pow_two]
      exact Nat.le_trans (Nat.mul_le_mul c c) (Nat.le_of_eq (by unfold sq;ac_rfl))
    · rw [Nat.mul_zero]; exact Nat.zero_le _
  have a : 2*M^j*W^(2*j) ≤ H^j := by
    have b := Nat.pow_le_pow_left enough j
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul] at b
    apply Nat.le_trans _ b
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simpa using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos pos pos))
  apply Nat.le_trans (m:=(2*M^j)*(C*cnt X (large A W))) (Nat.le_of_eq (by unfold X C;ac_rfl))
  apply Nat.le_trans (Nat.mul_le_mul_left _ v)
  rw [←Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ a)
  exact Nat.le_trans (mix pn nd mass rate sm) (Nat.le_of_eq (by ac_rfl))

end PathWeaverFormal.Ranked
