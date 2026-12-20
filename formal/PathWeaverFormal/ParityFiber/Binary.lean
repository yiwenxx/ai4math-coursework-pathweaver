import PathWeaverFormal.Ranked.Weight

/-!
Finite sums over the two-element field, encoded by parity of lists.
The lists of witnesses may include repetitions.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

def parity (xs : List α) (f : α → Bool) : Bool :=
  (xs.map f).foldr Bool.xor false

@[simp] theorem par_nil (f : α → Bool) : parity [] f=false := rfl
theorem par_cons (x : α) (xs : List α) (f : α → Bool) :
    parity (x::xs) f=(f x ^^ parity xs f) := rfl

theorem par_congr {xs : List α} {f g : α → Bool} (h : ∀ a∈xs, f a=g a) :
    parity xs f=parity xs g := congrArg (fun l : List Bool => l.foldr Bool.xor false) (List.map_congr_left h)

@[simp] theorem par_zero (xs : List α) : parity xs (fun _ => false)=false := by
  induction xs <;> simp [par_cons, *]

theorem par_false {xs : List α} {f : α → Bool} (h : ∀ a∈xs, f a=false) :
    parity xs f=false := (par_congr (g:=fun _ => false) h).trans (par_zero _)

theorem par_append (xs ys : List α) (f : α → Bool) :
    parity (xs++ys) f=(parity xs f ^^ parity ys f) := by
  induction xs <;> simp [par_cons, *]

theorem par_map (xs : List α) (f : β → Bool) (g : α → β) :
    parity (xs.map g) f=parity xs (fun a => f (g a)) := by
  simp [parity,Function.comp_def]

theorem par_pick (xs : List α) (P : α → Prop) (f : α → Bool) :
    parity (pick xs P) f=parity xs (fun a => decide (P a) && f a) := by
  induction xs with
  | nil => simp [pick]
  | cons x xs ih =>
    rw [pick_cons,par_cons]
    by_cases h : P x <;> simp [h,par_cons,ih]

theorem par_trim (xs : List α) (P : α → Prop) (f : α → Bool)
    (h : ∀ x∈xs, ¬ P x → f x=false) : parity (pick xs P) f=parity xs f := by
  rw [par_pick]
  exact par_congr (by intro x hx;by_cases a : P x <;> simp [a,h x hx])

theorem par_add (xs : List α) (f g : α → Bool) :
    parity xs (fun a => f a ^^ g a)=(parity xs f ^^ parity xs g) := by
  have e (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
    revert a b c d;decide
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [par_cons,par_cons,par_cons,ih,e]

theorem par_mul (xs : List α) (b : Bool) (f : α → Bool) :
    parity xs (fun a => b && f a)=(b && parity xs f) := by
  cases b <;> simp

theorem par_mul' (xs : List α) (f : α → Bool) (b : Bool) :
    parity xs (fun a => f a && b)=(parity xs f && b) := by
  cases b <;> simp

theorem par_swap (xs : List α) (ys : List β) (f : α → β → Bool) :
    parity xs (fun a => parity ys (f a))=parity ys (fun b => parity xs (fun a => f a b)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [par_cons,par_add,ih]

theorem par_grid (xs : List α) (ys : List β) (f : α × β → Bool) :
    parity (grid xs ys) f=parity xs (fun x => parity ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show grid (x::xs) ys=ys.map (x,·) ++ grid xs ys from List.flatMap_cons,
      par_append,par_map,ih,par_cons]

theorem par_dot (xs : List α) (ys : List β) (f : α → Bool) (g : β → Bool) :
    parity (grid xs ys) (fun z => f z.1 && g z.2)=(parity xs f && parity ys g) := by
  simp only [par_grid,par_mul,par_mul']

end
end PathWeaverFormal.ParityFiber
