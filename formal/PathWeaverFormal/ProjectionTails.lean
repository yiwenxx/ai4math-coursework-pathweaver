import PathWeaverFormal.SignMoments

/-!
Exponential tails for the energy and the number of moderately large
coordinates of a random sign projection. The powers are polynomial
moments, so there are no exponential functions in the proof.
-/
namespace PathWeaverFormal.ProjectionTails
open Classical FiniteTables Shell SignMoments
variable {α : Type} {D M B u t : Nat}

def prod (xs : List α) (f : α → Nat) := (xs.map f).prod
theorem prod_cons (xs : List α) (x : α) (f : α → Nat) :
    prod (x::xs) f=f x*prod xs f := by simp [prod]

theorem markov (xs : List α) (P : α → Prop) (f : α → Nat)
    (big : ∀ x, P x → B ≤ f x) : B*cnt xs P≤total xs f := by
  induction xs with
  | nil => simp [total,cnt]
  | cons x xs ih =>
    rw [cnt_cons,total_cons,Nat.mul_add]
    by_cases h : P x
    · rw [ite_eq_left h,Nat.mul_one]; have := big x h; omega
    · simp [h]; omega

theorem independent (xs : List α) (f : α → Nat) (n : Nat) :
    total (samples xs n) (fun v => prod (List.finRange n) (fun i => f (v i)))=(total xs f)^n := by
  induction n with
  | zero => simp [total,prod,samples]
  | succ n ih =>
    rw [samples,Nat.pow_succ',← ih]
    generalize samples xs n = ys
    clear ih
    induction xs with
    | nil => simp [total]
    | cons x xs step =>
      rw [List.flatMap_cons,total_cons,Nat.add_mul]
      have add (vs ws : List (Fin (n+1) → α)) (g : (Fin (n+1) → α) → Nat) :
          total (vs++ws) g=total vs g+total ws g := by simp [total]
      rw [add,step,← total_mul ys (f x)]
      unfold total prod
      simp [List.finRange_succ,Function.comp_def]

private theorem product_lower (xs : List α) (f : α → Nat) (B : Nat) :
    total xs f * B^xs.length ≤ B*prod xs (fun x => B+f x) := by
  have plain (ys : List α) : B^ys.length ≤ prod ys (fun x => B+f x) := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x ys ih =>
      rw [prod_cons,List.length_cons,Nat.pow_succ']
      exact Nat.mul_le_mul (Nat.le_add_right _ _) ih
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons,List.length_cons,Nat.pow_succ',prod_cons]
    have := Nat.mul_le_mul_left (B*f x) (plain xs)
    have := Nat.mul_le_mul_left B ih
    grind only

private theorem product_pow (xs : List α) (f : α → Nat) (n : Nat) :
    prod xs (fun x => f x^n)=(prod xs f)^n := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => rw [prod_cons,prod_cons,Nat.mul_pow,ih]

private theorem ratio (pos : 0<B) (slack : 2*M*u≤B) :
    (B+u)^M ≤ 2*B^M := by
  have term (n : Nat) : (B+u)^(n+1) ≤ B^(n+1)+(n+1)*u*(B+u)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have a := Nat.mul_le_mul_right B ih
      have b := Nat.mul_le_mul_left ((n+1)*u*(B+u)^n) (Nat.le_add_right B u)
      rw [Nat.pow_succ (B+u) (n+1),Nat.pow_succ B (n+1)]
      rw [Nat.pow_succ (B+u) n] at *
      grind only
  have h := term M
  rw [Nat.pow_succ (B+u) M,Nat.pow_succ B M] at h
  have a := Nat.mul_le_mul_right ((B+u)^M) slack
  apply Nat.le_of_mul_le_mul_left _ pos
  grind only

abbrev Matrix (M D : Nat) := Fin M → Fin D → Bool
def matrices (M D : Nat) := samples (signs D) M
def project (A : Matrix M D) (x : Point D) (i : Fin M) := dot x (A i)
def power (x : Point D) (A : Matrix M D) := norm (project A x)

theorem high (x : Point D) (pos : 0<norm x) (hm : 0<M) :
    2^M * cnt (matrices M D) (fun A => 64*M*norm x≤power x A) ≤ (matrices M D).length := by
  let B := 16*M*norm x
  let f v := (B+amp x v)^M
  let W (A : Matrix M D) := prod (List.finRange M) (fun i => f (A i))
  let large (A : Matrix M D) := 64*M*norm x≤power x A
  have bp : 0<B := Nat.mul_pos (Nat.mul_pos (by decide) hm) pos
  have slack : 2*M*(8*norm x) ≤ B := Nat.le_of_eq (by unfold B;grind only)
  have major (A : Matrix M D) (h : large A) : (4*B^M)^M≤W A := by
    unfold W f
    rw [product_pow _ (fun i => B+amp x (A i))]
    apply Nat.pow_le_pow_left
    have eq := product_lower (List.finRange M) (fun i => amp x (A i)) B
    rw [List.length_finRange] at eq
    apply Nat.le_of_mul_le_mul_left _ bp
    apply Nat.le_trans _ eq
    rw [← Nat.mul_assoc,Nat.mul_comm B 4]
    apply Nat.mul_le_mul_right
    change 4*B≤power x A
    unfold large at h
    unfold B;grind only
  have bound := markov (matrices M D) large W major
  have sum : total (matrices M D) W=(total (signs D) f)^M := independent _ _ _
  have low : total (signs D) f≤(signs D).length*(2*B^M) :=
    Nat.le_trans (weighted_power x B M bp (Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 8≤16))) (Nat.le_refl _)))
      (Nat.mul_le_mul_left _ (ratio bp slack))
  rw [sum] at bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.mul_pos (by decide : 0<2)
    (Nat.pow_pos bp (n := M))) (n := M))
  rw [← Nat.mul_assoc,← Nat.mul_pow,show 2*B^M*2=4*B^M by omega]
  apply Nat.le_trans bound
  apply Nat.le_trans (Nat.pow_le_pow_left low M)
  rw [Nat.mul_pow,Nat.mul_comm]
  unfold matrices
  rw [length_samples]
  exact Nat.le_refl _

private theorem decrease {a b : Nat} (le : a≤b) (half' : 2*a^128≤b^128) (size : 256*t≤M) :
    2^(2*t)*a^M ≤ b^M := by
  have h := Nat.pow_le_pow_left half' (2*t)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,show 128*(2*t)=256*t by omega] at h
  have r := Nat.mul_le_mul h (Nat.pow_le_pow_left le (M-256*t))
  rw [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le size] at r
  exact r

theorem low (x : Point D) (pos : 0<norm x) (size : 256*t≤M) :
    2^t * cnt (matrices M D) (fun A =>
      cnt (List.finRange M) (fun i => norm x≤2*amp x (A i))≤t) ≤ (matrices M D).length := by
  let P v := norm x≤2*amp x v
  let f v := if P v then 1 else 2
  let W (A : Matrix M D) := prod (List.finRange M) (fun i => f (A i))
  let few (A : Matrix M D) := cnt (List.finRange M) (fun i => P (A i)) ≤ t
  have avg (ys : List (Fin D → Bool)) : total ys f + cnt ys P = 2*ys.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [total_cons,cnt_cons,List.length_cons]
      by_cases h : P y <;> simp [f,h] at ih ⊢ <;> omega
  have base := avg (signs D)
  have half' := half (by decide : 0<128) (x := total (signs D) f) (y := cnt (signs D) P)
    (by have h : (signs D).length≤64*cnt (signs D) P := enough x pos; omega)
  rw [base] at half'
  have limit := decrease (by omega) half' size
  have prod2 (A : Matrix M D) (is : List (Fin M)) :
      2^is.length = 2^cnt is (fun i => P (A i)) * prod is (fun i => f (A i)) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.length_cons,Nat.pow_succ,cnt_cons,Nat.pow_add,prod_cons,ih]
      by_cases h : P (A i) <;> simp [f,h] <;> ac_rfl
  have weight (A : Matrix M D) (h : few A) : 2^M≤2^t*W A := by
    have p := prod2 A (List.finRange M)
    rw [List.length_finRange] at p
    rw [p]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  have h := markov (matrices M D) few (fun A => 2^t*W A) weight
  rw [total_mul] at h
  have eq : total (matrices M D) W=(total (signs D) f)^M := independent _ _ _
  rw [eq] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n := M))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left (2^t) h)
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.two_mul t]
  rw [Nat.mul_pow] at limit
  unfold matrices
  rw [length_samples]
  exact limit

#print axioms high
#print axioms low
end PathWeaverFormal.ProjectionTails
