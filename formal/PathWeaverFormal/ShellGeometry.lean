import PathWeaverFormal.FiniteTables

/-!
Squared distances on the integer lattice. All shell parameters are in
squared units. No floating point tolerances or measure assumptions.
-/
namespace PathWeaverFormal.Shell
open FiniteTables
variable {n m r k C w : Nat}

abbrev Point (n : Nat) := Fin n → Int
abbrev Cloud (m n : Nat) := Fin m → Point n
def sq (x : Int) : Nat := x.natAbs*x.natAbs
theorem sq_cast (x : Int) : (sq x : Int) = x*x := Int.natAbs_mul_self

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum
theorem total_cons {α : Type} (xs : List α) (x : α) (f : α → Nat) :
    total (x::xs) f=f x+total xs f := by simp [total]

theorem total_mono {α : Type} (xs : List α) {f g : α → Nat}
    (le : ∀ i, f i≤g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [total_cons,total_cons]; exact Nat.add_le_add (le i) ih

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun i => f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total_cons,total_cons,total_cons,ih]; omega

theorem total_mul {α : Type} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun i => a*f i)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [total_cons,total_cons,ih,Nat.mul_add]

theorem total_const {α : Type} (xs : List α) (a : Nat) :
    total xs (fun _ => a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [total_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem single_le {α : Type} {xs : List α} {i : α} (hi : i ∈ xs) (f : α → Nat) :
    f i ≤ total xs f := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    · have := ih h; omega

def norm (x : Point n) := total (List.finRange n) (fun j => sq (x j))
def dist (x y : Point n) := norm (fun j => x j-y j)
def Line (a b c d : Point n) :=
  ∀ j, a j+c j=2*b j ∧ b j+d j=2*c j

theorem abs_le_norm (x : Point n) (i : Fin n) : (x i).natAbs ≤ norm x := by
  have h : sq (x i) ≤ norm x :=
    single_le (xs := List.finRange n) (i := i) (by simp) (fun j => sq (x j))
  unfold sq at h
  by_cases pos : 0<(x i).natAbs
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos) h
  · omega

theorem line_equal {a b c d : Point n} (h : Line a b c d) (eq : b=c) : a=b := by
  subst c
  funext j
  have := h j
  omega

/-- Convexity at the first trisection point. -/
theorem inner {a b c d : Point n} (h : Line a b c d) (p : Point n) :
    3*dist b p+6*dist b c=2*dist a p+dist d p := by
  have localEq (j : Fin n) : 3*sq (b j-p j)+6*sq (b j-c j)=2*sq (a j-p j)+sq (d j-p j) := by
    have ha : a j=2*b j-c j := by have := h j; omega
    have hd : d j=2*c j-b j := by have := h j; omega
    rw [ha,hd]
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,sq_cast]
    grind only
  unfold dist norm
  rw [← total_mul,← total_mul,← total_mul,← total_add,← total_add]
  exact congrArg _ (funext localEq)

def jump (k C : Nat) := (1+18*C)*k

theorem triangle (x y z : Int) (k : Nat) :
    k*sq (x-z) ≤ (k+1)*sq (y-z)+k*(k+1)*sq (x-y) := by
  have h := Int.sq_nonneg ((y-z)-(k : Int)*(x-y))
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,sq_cast]
  grind only

theorem expanded {a b c d : Point n} (h : Line a b c d)
    (pos : 0<k) (size : r≤k^2) (small : dist b c≤C*w)
    {p : Point n} (near : dist d p≤r*w) : dist a p≤(r+jump k C)*w := by
  have step : dist a d=9*dist b c := by
    unfold dist norm
    rw [← total_mul]
    apply congrArg
    funext i
    have t : a i-d i=3*(b i-c i) := by have := h i; omega
    change sq (a i-d i) = 9 * sq (b i-c i)
    rw [t]
    apply Int.ofNat_inj.mp
    simp only [sq_cast,Int.natCast_mul]
    grind only
  have le : k*dist a p ≤ (k+1)*dist d p+k*(k+1)*dist a d := by
    unfold dist norm
    rw [← total_mul,← total_mul,← total_mul,← total_add]
    exact total_mono _ (fun i => triangle _ _ _ _)
  rw [step] at le
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans le
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ near)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 9 small)))
  have ks : k+1≤2*k := by omega
  have u := Nat.mul_le_mul_right w size
  have v := Nat.mul_le_mul_right (9*(C*w)) (Nat.mul_le_mul_left k ks)
  unfold jump
  grind only

theorem deep {a b c d : Point n} (h : Line a b c d)
    (big : w≤dist b c) {p : Point n} (near₁ : dist a p≤r*w) (near₂ : dist d p≤r*w) :
    dist b p + w ≤ r*w := by
  have := inner h p
  omega

end PathWeaverFormal.Shell
