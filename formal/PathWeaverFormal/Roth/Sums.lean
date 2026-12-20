import PathWeaverFormal.Roth.Numbers
import PathWeaverFormal.SiftRectangles

/-!
Finite sums and changes of variables for either scalar ring. Index sets
are lists, and results that need a set explicitly require no repetitions.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical Sift
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {α β K : Type} [CommRing K] {n : Nat}

def sm (xs : List α) (f : α → K) : K :=
  xs.foldr (fun x s => f x+s) 0

abbrev G (n : Nat) := Fin n
abbrev space (n : Nat) := List.finRange n
abbrev whole (f : G n → K) : K := sm (space n) f

namespace sm
variable {xs : List α} {ys : List β} {f g : α → K}

@[simp] theorem nil (f : α → K) : sm [] f=0 := rfl
theorem cons (x : α) (xs : List α) (f : α → K) : sm (x::xs) f=f x+sm xs f := rfl

theorem eq (h : ∀ i ∈ xs, f i=g i) : sm xs f=sm xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons,cons,h _ (by simp),ih (fun i hi => h _ (by simp [hi]))]

theorem map (xs : List α) (f : α → β) (g : β → K) :
    sm (xs.map f) g=sm xs (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,cons,ih,cons]

theorem append (xs ys : List α) (f : α → K) :
    sm (xs++ys) f=sm xs f+sm ys f := by
  induction xs with
  | nil => rw [List.nil_append,nil,AddCommMonoid.zero_add]
  | cons x xs ih => rw [List.cons_append,cons,ih,cons,Semiring.add_assoc]

theorem grid_sum (xs : List α) (ys : List β) (f : α × β → K) :
    sm (grid xs ys) f=sm xs (fun x => sm ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show grid (x::xs) ys=ys.map (x,·)++grid xs ys from List.flatMap_cons,append,map,ih]
    rfl

theorem add (xs : List α) (f g : α → K) :
    sm xs (fun x => f x+g x)=sm xs f+sm xs g := by
  induction xs with
  | nil => rw [nil,nil,nil,Semiring.add_zero]
  | cons x xs ih => rw [cons,ih,cons,cons];grind only

theorem sub (xs : List α) (f g : α → K) :
    sm xs (fun x => f x-g x)=sm xs f-sm xs g := by
  induction xs with
  | nil => rw [nil,nil,nil];grind only
  | cons x xs ih => rw [cons,ih,cons,cons];grind only

theorem mul (xs : List α) (c : K) (f : α → K) :
    sm xs (fun x => c*f x)=c*sm xs f := by
  induction xs with
  | nil => rw [nil,nil,Semiring.mul_zero]
  | cons x xs ih => rw [cons,ih,cons,Semiring.left_distrib]

theorem right (xs : List α) (f : α → K) (c : K) :
    sm xs (fun x => f x*c)=sm xs f*c := by
  rw [CommRing.mul_comm _ c,← mul]
  exact eq (fun _ _ => CommRing.mul_comm _ _)

theorem const (xs : List α) (c : K) :
    sm xs (fun _ => c)=(xs.length:K)*c := by
  induction xs with
  | nil => rw [nil,List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
  | cons x xs ih =>
    rw [cons,ih,List.length_cons,Semiring.natCast_succ];grind only

theorem zero (xs : List α) : sm xs (fun _ => (0:K))=0 := by
  rw [const,Semiring.mul_zero]

theorem vanish (h : ∀ x ∈ xs, f x=0) : sm xs f=0 :=
  (eq h).trans (zero _)

theorem swap (xs : List α) (ys : List β) (f : α → β → K) :
    sm xs (fun x => sm ys (f x))=sm ys (fun y => sm xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [nil,zero]
  | cons x xs ih =>
    rw [cons,ih]
    simp only [cons,add]

theorem product (xs : List α) (ys : List β) (f : α → K) (g : β → K) :
    sm xs f*sm ys g=sm xs (fun x => sm ys (fun y => f x*g y)) := by
  simp only [mul,right]

theorem filter (xs : List α) (P : α → Prop) (f : α → K) :
    sm (pick xs P) f=sm xs (fun x => if P x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pick_cons,cons]
    by_cases h : P x
    · rw [ite_eq_left h,ite_eq_left h,cons,ih]
    · rw [ite_eq_right h,ite_eq_right h,AddCommMonoid.zero_add,ih]

theorem indicator (xs : List α) (P : α → Prop) :
    sm xs (fun x => if P x then (1:K) else 0)=(FiniteTables.cnt xs P:K) := by
  rw [← filter,const,Semiring.mul_one,length_pick]

theorem single {x : α} (nd : xs.Nodup) (mem : x ∈ xs)
    (h : ∀ t ∈ xs, t≠x → f t=0) : sm xs f=f x := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rw [cons]
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|t
    · rw [vanish (fun y hy => h _ (by simp [hy]) (fun e => no (e ▸ hy))),Semiring.add_zero]
    · rw [h a (by simp) (fun e => no (e.symm ▸ t)),AddCommMonoid.zero_add]
      exact ih rest t (fun u hu => h _ (by simp [hu]))

theorem reindex (xs : List α) (ys : List β) (p : α → β) (q : β → α) (f : β → K)
    (nx : xs.Nodup) (ny : ys.Nodup) (xp : ∀ x ∈ xs, p x ∈ ys ∧ q (p x)=x)
    (yq : ∀ y ∈ ys, q y ∈ xs ∧ p (q y)=y) :
    sm xs (fun x => f (p x))=sm ys f := by
  let W (x : α) (y : β) : K := if p x=y then f y else 0
  have a : sm xs (fun x => f (p x))=sm xs (fun x => sm ys (W x)) := by
    apply eq
    intro x hx
    rw [single ny (xp x hx).1 (by intro y _ ne;unfold W;exact ite_eq_right (Ne.symm ne))]
    simp [W]
  rw [a,swap]
  apply eq
  intro y hy
  rw [single nx (yq y hy).1]
  · simp [W,(yq y hy).2]
  · intro x hx ne
    unfold W
    exact ite_eq_right (fun e => ne ((xp x hx).2.symm.trans (congrArg q e)))

theorem permute (p q : G n → G n) (f : G n → K)
    (a : ∀ x, q (p x)=x) (b : ∀ y, p (q y)=y) :
    whole (fun x => f (p x))=whole f :=
  reindex _ _ p q f (List.nodup_finRange _) (List.nodup_finRange _)
    (fun _ _ => ⟨List.mem_finRange _,a _⟩) (fun _ _ => ⟨List.mem_finRange _,b _⟩)

section
variable [NeZero n]
theorem shift (s : G n) (f : G n → K) :
    whole (fun x => f (x+s))=whole f :=
  permute (·+s) (·-s) f (by intro;grind only) (by intro;grind only)
theorem minus (s : G n) (f : G n → K) :
    whole (fun x => f (x-s))=whole f :=
  permute (·-s) (·+s) f (by intro;grind only) (by intro;grind only)
theorem flip (s : G n) (f : G n → K) :
    whole (fun x => f (s-x))=whole f :=
  permute (s-·) (s-·) f (by intro;grind only) (by intro;grind only)
end
end sm

namespace sm
variable {xs : List α} {f g : α → Real}

theorem le (h : ∀ i ∈ xs, f i≤g i) : sm xs f≤sm xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    rw [cons,cons]
    have := h x (by simp)
    have := ih (fun i hi => h _ (by simp [hi]))
    grind only

theorem nonneg (h : ∀ i ∈ xs, 0≤f i) : 0≤sm xs f := by
  have := le (f := fun _ => 0) h
  rw [zero] at this;exact this

theorem cast (xs : List α) (f : α → Nat) :
    (↑(Shell.total xs f):Real)=sm xs (fun i => (f i:Real)) := by
  induction xs with
  | nil => exact Semiring.natCast_zero
  | cons x xs ih => rw [Shell.total_cons,Semiring.natCast_add,ih,cons]

theorem below {b : Real} (h : ∀ i ∈ xs, f i≤b) : sm xs f ≤ (xs.length:Real)*b :=
  le_trans (le h) (le_of_eq (const _ _))

theorem above {b : Real} (h : ∀ i ∈ xs, b≤f i) : (xs.length:Real)*b ≤ sm xs f :=
  le_trans (le_of_eq (const _ _).symm) (le h)

theorem find (pos : 0<xs.length) (good : sm xs f≤sm xs g) :
    ∃ i ∈ xs, f i≤g i := by
  apply Classical.byContradiction
  intro no
  have h (x) (hx : x ∈ xs) : g x<f x := by
    have e : ¬ f x≤g x := fun p => no ⟨x,hx,p⟩
    grind only
  cases xs with
  | nil => simp at pos
  | cons x xs =>
    have := h x (by simp)
    have t : sm xs g ≤ sm xs f := le (fun i hi => le_of_lt (h _ (by simp [hi])))
    rw [cons,cons] at good
    grind only

theorem pick_high {b : Real} (pos : 0<xs.length) (h : (xs.length:Real)*b≤sm xs f) :
    ∃ i ∈ xs, b≤f i :=
  find (f := fun _ => b) pos (le_trans (le_of_eq (const _ _)) h)

theorem contained {ys : List α} (sub : xs ⊆ ys) (nx : xs.Nodup) (ny : ys.Nodup)
    (h : ∀ i ∈ ys, 0≤f i) : sm xs f ≤ sm ys f := by
  let Z := pick ys (fun i => i ∈ xs)
  have e : sm xs f=sm Z f :=
    reindex xs Z id id f nx (nodup_pick _ ny)
      (fun _ hx => ⟨picked.mpr ⟨sub hx,hx⟩,rfl⟩) (fun _ hy => ⟨(picked.mp hy).2,rfl⟩)
  rw [e]
  unfold Z
  rw [filter]
  exact le (fun i hi => by split;exact le_refl _;exact h _ hi)

end sm
end
end PathWeaverFormal.Roth
