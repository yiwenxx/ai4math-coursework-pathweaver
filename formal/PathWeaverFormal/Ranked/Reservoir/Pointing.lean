import PathWeaverFormal.Ranked.Lists

/-!
Pointing to a marked position in an ordered independent sample.
The score may already average over a second, independent sample.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

theorem weighted (xs : List α) (P : α → Prop) (f : α → Nat)
    (h : ∀ x∈xs, P x → K*f x≤B) :
    K*total xs (fun x => (if P x then 1 else 0)*f x) ≤ cnt xs P*B := by
  rw [← total_mul,indicator,Nat.mul_comm _ B,← total_mul]
  apply sum_on
  intro x hx
  by_cases p : P x
  · simpa only [p,ite_true,Nat.one_mul,Nat.mul_one] using h x hx p
  · simp [p]

private theorem point (xs : List α) (P : α → Prop) (f : List α → Nat)
    (sym : ∀ u v : List α, (∀ x, x∈u ↔ x∈v) → f u=f v) (r : Nat) :
    total (words xs (r+1)) (fun w => cnt w P*f w) =
      (r+1)*total xs (fun x => (if P x then 1 else 0)*
        total (words xs r) (fun w => f (x::w))) := by
  induction r generalizing f with
  | zero =>
    rw [word_sum,Nat.one_mul]
    apply sum_eq
    intro x _
    change cnt [x] P*f [x]+0=(if P x then 1 else 0)*(f [x]+0)
    rw [cnt_cons,show cnt ([] : List α) P=0 from rfl,Nat.zero_add,Nat.add_zero,Nat.add_zero]
  | succ r ih =>
    let U := words xs (r+1)
    let g (x : α) := total U (fun w => cnt w P*f (x::w))
    let h (x : α) := (if P x then 1 else 0)*total U (fun w => f (x::w))
    have e (x) : total U (fun w => cnt (x::w) P*f (x::w))=g x+h x := by
      simp only [g,h,cnt_cons,Nat.add_mul,total_add,total_mul]
    have a (x) : g x=(r+1)*total xs (fun y => (if P y then 1 else 0)*
        total (words xs r) (fun w => f (y::x::w))) := by
      rw [show g x=(r+1)*total xs (fun y => (if P y then 1 else 0)*
        total (words xs r) (fun w => f (x::y::w))) from
          ih (fun v => f (x::v)) (fun u v q => sym _ _ (by simp [q]))]
      congr 1
      apply sum_eq
      intro y _
      congr 1
      apply sum_eq
      intro w _
      exact sym _ _ (by simp [or_left_comm])
    have b : total xs g = (r+1)*total xs h := by
      rw [sum_eq _ _ _ (fun x _ => a x),total_mul]
      rw [sum_swap xs xs (fun x y => (if P y then 1 else 0)*
        total (words xs r) (fun w => f (y::x::w)))]
      simp only [h,U,word_sum,total_mul]
    rw [word_sum]
    change total xs (fun x => total U (fun w => cnt (x::w) P*f (x::w))) = _*total xs h
    simp only [e,total_add,b,Nat.succ_mul]

theorem marked (xs : List α) (P : α → Prop) (f : List α → Nat)
    (sym : ∀ u v : List α, (∀ x, x∈u ↔ x∈v) → f u=f v)
    (step : ∀ x∈xs, P x → K*total (words xs r) (fun w => f (x::w))≤B) :
    K*total (words xs (r+1)) (fun w => cnt w P*f w)≤(r+1)*cnt xs P*B := by
  rw [point _ _ _ sym,Nat.mul_left_comm,Nat.mul_assoc (r+1)]
  exact Nat.mul_le_mul_left _ (weighted xs P _ step)

theorem quarter (xs : List α) (P : α → Prop) (f : List α → Nat)
    (sym : ∀ u v : List α, (∀ x, x∈u ↔ x∈v) → f u=f v)
    (rare : 8*r*cnt xs P≤xs.length)
    (step : ∀ x∈xs, P x → K*total (words xs (r-1)) (fun w => f (x::w))≤xs.length^(r-1)*B) :
    8*K*total (words xs r) (fun w => cnt w P*f w)≤xs.length^r*B := by
  cases r with
  | zero => simp [words,total,cnt]
  | succ r =>
    rw [Nat.add_sub_cancel] at step
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (marked xs P f sym step))
    rw [Nat.pow_succ']
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rare))
    exact Nat.le_of_eq (by ac_rfl)

def mass (xs : List α) (ys : List β) (P : α → β → Prop) :=
  total xs (fun x => cnt ys (P x))

theorem mass_swap (xs : List α) (ys : List β) (P : α → β → Prop) :
    mass xs ys P=mass ys xs (fun y x => P x y) := count_swap _ _ _

theorem mass_head (xs : List α) (ys : List β) (P : List α → β → Prop) (r : Nat) :
    mass (words xs (r+1)) ys P =
      total xs (fun x => mass (words xs r) ys (fun w => P (x::w))) := word_sum .. 

theorem mass_top (xs : List α) (ys : List β) (P : α → β → Prop) :
    mass xs ys P ≤ xs.length*ys.length := by
  rw [←total_const]
  exact sum_on _ _ _ (fun _ _ => cnt_le ..)

theorem split_cost (xs : List α) (ys : List β) (P : α → β → Prop)
    (f : α → Nat) (g : β → Nat)
    (cover : ∀ x∈xs, ∀ y∈ys, P x y → 0<f x ∨ 0<g y) :
    mass xs ys P ≤ total xs (fun x => f x*cnt ys (P x)) +
      total ys (fun y => g y*cnt xs (fun x => P x y)) := by
  unfold mass
  simp only [indicator,←total_mul]
  rw [sum_swap ys xs (fun y x => g y*(if P x y then 1 else 0)),←total_add]
  apply sum_on
  intro x hx
  rw [←total_add]
  apply sum_on
  intro y hy
  by_cases h : P x y
  · have := cover x hx y hy h
    simp only [h,ite_true,Nat.mul_one]
    omega
  · simp [h]

end
end PathWeaverFormal.Ranked.Reservoir
