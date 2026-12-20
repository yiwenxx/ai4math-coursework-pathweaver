import PathWeaverFormal.Ranked.Words

/-!
If no word in a family vanishes on the sampled coordinates, some
nonempty sublist shows an unusually large parity bias.  All estimates
are integral and allow repeated coordinates.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

abbrev Row (n : Nat) := Fin n → Bool

def off (x : Row n) (w : List (Fin n)) : Prop := ∀ a ∈ w, x a=false
def miss (A : List (Row n)) (w : List (Fin n)) : Prop := ∀ x ∈ A, ¬off x w
def sg (x : Row n) (a : Fin n) : Int := if x a then -1 else 1
def parity (x : Row n) : List (Fin n) → Int
  | [] => 1
  | a::w => sg x a * parity x w
def bias (A : List (Row n)) (w : List (Fin n)) := zs A (fun x => parity x w)
def large (A : List (Row n)) (W : Nat) (w : List (Fin n)) :=
  w.length≠0 ∧ A.length ≤ W^w.length * (bias A w).natAbs

theorem zs_const (xs : List α) (c : Int) : zs xs (fun _ => c) = (xs.length:Int)*c := by
  induction xs with
  | nil => simp [zs]
  | cons a xs ih => rw [zs_cons,ih,List.length_cons];grind

theorem zs_right (xs : List α) (b : Int) (f : α → Int) :
    zs xs (fun x => f x*b)=zs xs f*b := by
  simp only [Int.mul_comm _ b,zs_mul]

theorem zs_sub (xs : List α) (f g : α → Int) :
    zs xs (fun x => f x-g x)=zs xs f-zs xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [zs_cons,zs_cons,zs_cons,ih];omega

theorem zs_on (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x≤g x) : zs xs f≤zs xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [zs_cons,zs_cons]
    exact Int.add_le_add (h _ (by simp)) (ih (fun _ hx => h _ (by simp [hx])))

private theorem first_term (l : Nat) :
    zs (masks l) (fun u => if takeN u=0 then 1 else 0)=1 := by
  induction l with
  | zero => simp [masks,words,zs,takeN]
  | succ l ih =>
    unfold masks at *
    rw [word_zs]
    simp only [zs_cons,takeN,Nat.succ_ne_zero,ite_false,zs_const,Int.mul_zero,
      Int.zero_add]
    exact (Int.add_zero _).trans ih

theorem full_sum (x : Row n) (w : List (Fin n)) :
    zs (masks w.length) (fun u => parity x (cut u w).1) =
      if off x w then 2^w.length else 0 := by
  induction w with
  | nil => simp [off,masks,words,zs,cut,parity]
  | cons a w ih =>
    rw [List.length_cons,masks,word_zs]
    unfold masks at ih
    simp only [zs_cons,cut,parity,zs_mul,ih]
    have o : off x (a::w) ↔ x a=false ∧ off x w := by simp [off]
    by_cases h : off x w <;> cases e : x a <;>
      simp [zs,sg,o,e,h,Int.pow_succ] <;> omega

theorem detects {A : List (Row n)} {w : List (Fin n)} (p : 0<A.length)
    (pos : 0<W) (wgt : (W+1)^w.length≤2*W^w.length) (fail : miss A w) :
    ∃ u ∈ masks w.length, large A W (cut u w).1 := by
  apply Classical.byContradiction
  intro no
  let R := W^w.length
  have sum : zs (masks w.length) (fun u => bias A (cut u w).1)=0 := by
    unfold bias
    rw [zs_comm]
    apply Eq.trans (b:=zs A (fun _ => 0))
    · exact zs_congr (fun x hx => by rw [full_sum,ite_eq_right (fail x hx)])
    · simp [zs_const]
  let C : Int := 2*(A.length:Int)-1
  have comp (u : List Bool) (h : u ∈ masks w.length) :
      (R:Int)*C*(if takeN u=0 then 1 else 0) ≤
        ((A.length:Int)-1)*(W^passN u:Nat)+(R:Int)*bias A (cut u w).1 := by
    have a := cut_first (w:=w) (mask_len h)
    have e := (split_len u).trans (mask_len h)
    by_cases b : takeN u=0
    · have y : (cut u w).1=[] := List.eq_nil_of_length_eq_zero (a.trans b)
      rw [ite_eq_left b,show passN u=w.length by omega,y,bias]
      simp only [parity,zs_const,Int.mul_one]
      unfold C R
      grind
    · have q : W^takeN u*(bias A (cut u w).1).natAbs < A.length :=
        Nat.lt_of_not_ge (fun bad => no ⟨u,h,by unfold large;rw [a];exact ⟨b,bad⟩⟩)
      rw [ite_eq_right b,Int.mul_zero]
      have t : -((A.length:Int)-1) ≤ (W^takeN u:Nat)*(bias A (cut u w).1:Int) := by
        have c : -(((bias A (cut u w).1).natAbs:Nat):Int) ≤ bias A (cut u w).1 := by omega
        have l := Int.mul_le_mul_of_nonneg_left c (Int.natCast_nonneg (W^takeN u))
        rw [Int.mul_neg,← Int.natCast_mul] at l
        omega
      have mul := Int.mul_le_mul_of_nonneg_left t (Int.natCast_nonneg (W^passN u))
      have eq : R=W^passN u*W^takeN u := by unfold R; rw [←Nat.pow_add,Nat.add_comm,e]
      rw [eq,Int.natCast_mul]
      grind only
  have z := zs_on _ _ _ comp
  rw [zs_mul,first_term,Int.mul_one,zs_add,zs_mul,zs_cast,masks_sum,
    zs_mul,sum,Int.mul_zero,Int.add_zero] at z
  have b := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr wgt)
    (by omega : 0≤(A.length:Int)-1)
  have q := Int.le_trans z b
  change (R:Int)*C ≤ ((A.length:Int)-1)*((2*R:Nat):Int) at q
  have pr : 0<R := Nat.pow_pos pos
  unfold C at q
  grind

end PathWeaverFormal.Ranked
