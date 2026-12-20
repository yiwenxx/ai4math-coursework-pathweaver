import PathWeaverFormal.Alternating.Batches.Main

/-! An exponential bound on tuples containing too few hits. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches ProjectionTails

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {a b : Nat}

theorem halve (x y : Nat) (le : x≤y) (h : y≤256*(y-x)) (s : 256*b≤n) :
    2^b*x^n≤y^n := by
  have f := half (x:=x) (y:=y-x) (k:=256) (by decide) (by omega)
  rw [Nat.add_sub_of_le le] at f
  obtain ⟨c,eq⟩ := Nat.exists_eq_add_of_le s
  rw [eq,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,← Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left f _) (Nat.pow_le_pow_left le _)

theorem mass (xs : List α) (P : α → Prop) :
    total xs (fun x => if P x then 1 else 2)+cnt xs P=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons,cnt_cons,List.length_cons]
    split <;> omega

theorem statistic (xs : List α) (P : α → Prop) :
    prod xs (fun x => if P x then 1 else 2)=2^(cnt xs (fun x => ¬P x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prod_cons,cnt_cons,ih]
    by_cases h : P x
    · simp [h]
    · simp [h,Nat.pow_succ']

theorem lower_tail (xs : List α) (P : α → Prop) (many : xs.length≤128*cnt xs P)
    (budget : 256*(d+a)≤t) :
    2^d * cnt (samples xs t) (fun f => successes f P≤a) ≤ (samples xs t).length := by
  let w (x : α) := if P x then 1 else 2
  let f (v : Fin t → α) := prod (List.finRange t) (fun i => w (v i))
  let X := samples xs t
  have b := markov X (fun f => successes f P≤a) f (B:=2^(t-a)) (by
    intro v h
    unfold f w
    rw [statistic _ (fun i => P (v i))]
    have le := cnt_neg (List.finRange t) (fun i => P (v i))
    rw [List.length_finRange] at le
    unfold successes at h
    exact Nat.pow_le_pow_right (by decide) (by omega))
  unfold X f at b
  rw [independent] at b
  have m : total xs w + cnt xs P=2*xs.length := mass xs P
  have z := halve (total xs w) (2*xs.length) (by omega) (by omega) budget
  have q := Nat.le_trans (Nat.mul_le_mul_left (2^(d+a)) b) z
  rw [← Nat.mul_assoc,← Nat.pow_add,show d+a+(t-a)=t+d by omega,
    Nat.pow_add,Nat.mul_assoc,Nat.mul_pow] at q
  rw [length_samples]
  exact Nat.le_of_mul_le_mul_left q (Nat.two_pow_pos _)

theorem simultaneously (xs : List α) (ys : List β) (P : β → α → Prop)
    (pos : 0<xs.length) (size : ys.length<2^d) (budget : 256*(d+a)≤t) :
    ∃ f : Fin t → α, ∀ y ∈ ys, xs.length≤128*cnt xs (P y) → a<successes f (P y) := by
  let Z := samples xs t
  let bad (y : β) (f : Fin t → α) := xs.length≤128*cnt xs (P y) ∧ successes f (P y)≤a
  have one (y) (_ : y∈ys) : 2^d*cnt Z (bad y)≤Z.length := by
    by_cases h : xs.length≤128*cnt xs (P y)
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (cnt_mono (fun _ _ z => z.2)))
        (lower_tail xs _ h budget)
    · simp [bad,h,cnt_const]
  have p : 0<Z.length := by unfold Z;rw [length_samples];exact Nat.pow_pos pos
  have b := Nat.lt_of_le_of_lt (cnt_union Z ys bad one) (Nat.mul_lt_mul_of_pos_right size p)
  apply Classical.byContradiction
  intro no
  have all (f : Fin t → α) : ∃ y ∈ ys, bad y f := by
    apply Classical.byContradiction
    intro h
    exact no ⟨f,fun y hy m => Nat.lt_of_not_ge fun u => h ⟨y,hy,m,u⟩⟩
  rw [cnt_congr _ (Q:=fun _ => True) (fun f _ => iff_true_intro (all f)),cnt_const,ite_true] at b
  exact Nat.lt_irrefl _ b

end
end Checks
end PathWeaverFormal.Alternating
