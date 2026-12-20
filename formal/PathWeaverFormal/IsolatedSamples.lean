import PathWeaverFormal.FiniteTables

/-!
Short bucket labels identify a near sample among all expanded competitors.
The extra dummy outcomes make expected counts exact rational numbers.
-/
namespace PathWeaverFormal.IsolatedSamples
open Classical FiniteTables
variable {α : Type} {n Z Y H Q : Nat}

def Isolated (P E : α → Prop) (v : Fin n → α) :=
  ∃ i, P (v i) ∧ ∀ j, E (v j) → i=j

theorem isolation (xs : List α) (P E : α → Prop) (sub : ∀ x, P x → E x) (n : Nat) :
    cnt (samples xs n) (Isolated P E) * cnt xs (fun x => ¬ E x) =
    n * cnt xs P * cnt xs (fun x => ¬ E x)^n := by
  let U (x : α) := ¬E x
  induction n with
  | zero => simp [samples,Isolated,cnt]
  | succ n ih =>
    let left (v : Fin (n+1) → α) := P (v 0) ∧ ∀ j : Fin n, U (v j.succ)
    let right (v : Fin (n+1) → α) := U (v 0) ∧ Isolated P E (fun j : Fin n => v j.succ)
    have split (v : Fin (n+1) → α) : Isolated P E v ↔ left v ∨ right v := by
      constructor
      · rintro ⟨i,h,ok⟩
        cases i using Fin.cases with
        | zero =>
          exact Or.inl ⟨h,fun j he => (Fin.succ_ne_zero j) (ok j.succ he).symm⟩
        | succ i =>
          exact Or.inr ⟨fun he => (Fin.succ_ne_zero i) (ok 0 he),
            i,h,fun j hj => Fin.succ_inj.mp (ok j.succ hj)⟩
      · rintro (⟨hp,h⟩|⟨miss,i,hp,h⟩)
        · refine ⟨0,hp,?_⟩
          intro j he
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact False.elim (h j he)
        · refine ⟨i.succ,hp,?_⟩
          intro j he
          cases j using Fin.cases with
          | zero => exact False.elim (miss he)
          | succ j => exact congrArg Fin.succ (h j he)
    rw [cnt_pieces split (fun v a b => b.1 (sub _ a.1)),samples,
      rect xs _ P (fun v => ∀ j, U (v j)) left (by simp [left]),
      rect xs _ U (Isolated P E) right (by simp [right]),cnt_all,Nat.add_mul,
      Nat.mul_assoc (cnt xs U),ih,Nat.succ_mul n,Nat.add_mul,Nat.pow_succ]
    unfold U
    exact Nat.add_comm _ _ |>.trans (by congr 1 <;> ac_rfl)

theorem any_bound (xs : List α) (P : α → Prop) (n : Nat) :
    cnt (samples xs n) (fun v => ∃ i, P (v i))*xs.length ≤
      n*cnt xs P*(samples xs n).length := by
  cases n with
  | zero => simp [samples,cnt]
  | succ n =>
    apply Nat.le_trans (Nat.mul_le_mul_right _ (cnt_any xs P (n+1)))
    rw [Nat.add_sub_cancel,length_samples,Nat.pow_succ,Nat.mul_assoc (Nat.succ n * _)]
    exact Nat.le_refl _

private theorem bucket (xs : List α) (P E : α → Prop) (sub : ∀ x, P x → E x)
    (hz : 0<Z) (hy : 0<Y) (hh : 0<H) (len : xs.length=4*H*Y*Z)
    (small : cnt xs P=Y) (big : cnt xs E≤H*Y) :
    (samples xs Z).length ≤ 8*H*cnt (samples xs Z) (Isolated P E) := by
  let U (x : α) := ¬E x
  let W := samples xs Z
  have pos : 0<xs.length := by rw [len]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh) hy) hz
  have miss : W.length ≤ 2*cnt xs U^Z := by
    let B (v : Fin Z → α) := ∃ i, E (v i)
    have loss : 4*cnt W B ≤ W.length := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left 4 (any_bound xs E Z))
      apply Nat.le_trans (Nat.mul_le_mul_left 4
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Z big)))
      rw [len]
      exact Nat.le_of_eq (by ac_rfl)
    have count : cnt W (fun v => ¬B v)=cnt xs U^Z := by
      rw [← cnt_all]
      apply cnt_congr
      simp [B,U]
    have eq := cnt_neg W B
    omega
  have eq : cnt W (Isolated P E)*cnt xs U=Z*Y*cnt xs U^Z := by
    simpa only [small] using isolation xs P E sub Z
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hz hy)
  calc
    _ ≤ (2*cnt xs U^Z)*(Z*Y) := Nat.mul_le_mul_right _ miss
    _ = 2*(cnt W (Isolated P E)*cnt xs U) := by rw [eq]; ac_rfl
    _ ≤ 2*(cnt W (Isolated P E)*xs.length) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cnt_le _ _))
    _ = _ := by rw [len,show 8=2*4 by decide]; unfold W; ac_rfl

abbrev Draw (α : Type) (H Z : Nat) := Fin (8*H) → Fin Z → α

def Useful (P E : α → Prop) (v : Draw α H Z) := ∃ i, Isolated P E (v i)
def Hit (P : α → Prop) (v : Draw α H Z) := ∃ i j, P (v i j)
def draws (xs : List α) (H Z : Nat) := samples (samples xs Z) (8*H)

theorem abundant (xs : List α) (P E : α → Prop) (sub : ∀ x, P x → E x)
    (hz : 0<Z) (hy : 0<Y) (hh : 0<H) (len : xs.length=4*H*Y*Z)
    (small : cnt xs P=Y) (big : cnt xs E≤H*Y) :
    (draws xs H Z).length ≤ 2*cnt (draws xs H Z) (Useful P E) := by
  let ws := samples xs Z
  let B := Isolated (n := Z) P E
  let A (v : Fin Z → α) := ¬B v
  have sum : cnt ws A+cnt ws B=ws.length := cnt_neg _ _
  have h := half (x := cnt ws A) (y := cnt ws B) (Nat.mul_pos (by decide : 0<8) hh)
    (by rw [sum]; exact bucket xs P E sub hz hy hh len small big)
  have miss : cnt (draws xs H Z) (fun v => ¬Useful P E v)=cnt ws A^(8*H) := by
    rw [← cnt_all]
    exact cnt_congr _ (fun _ _ => by simp [Useful,A,B])
  rw [sum,← length_samples] at h
  have t := cnt_neg (draws xs H Z) (Useful P E)
  change 2*cnt ws A^(8*H)≤(draws xs H Z).length at h
  omega

theorem rare (xs : List α) (P : α → Prop)
    (hz : 0<Z) (hy : 0<Y) (hh : 0<H) (len : xs.length=4*H*Y*Z)
    (few : Q*cnt xs P ≤ Y) :
    Q*cnt (draws xs H Z) (Hit P) ≤ 2*(draws xs H Z).length := by
  let ws := samples xs Z
  let R (v : Fin Z → α) := ∃ j, P (v j)
  have pos : 0<xs.length := by rw [len]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh) hy) hz
  have sw : 0<ws.length := by rw [length_samples]; exact Nat.pow_pos pos
  apply Nat.le_of_mul_le_mul_right _ sw
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc Q]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (any_bound ws R (8*H))))
  calc
    _ = 8*H*Q*(cnt ws R*xs.length)*(draws xs H Z).length := by unfold draws ws; ac_rfl
    _ ≤ 8*H*Q*(Z*cnt xs P*ws.length)*(draws xs H Z).length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (any_bound xs P Z))
    _ = (2*(draws xs H Z).length*ws.length)*(4*H*(Q*cnt xs P)*Z) := by rw (occs := .pos [1]) [show 8=2*4 by decide]; ac_rfl
    _ ≤ _ := by
      rw [len]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few))

def pad (xs : List α) (Y H : Nat) :=
  xs.map some ++ List.replicate (4*H*Y*xs.length-xs.length) (none : Option α)

def holds (P : α → Prop) (x : Option α) := ∃ y, x=some y ∧ P y

theorem pad_len (xs : List α) (hy : 0<Y) (hh : 0<H) :
    (pad xs Y H).length=4*H*Y*xs.length := by
  simp only [pad,List.length_append,List.length_map,List.length_replicate]
  have := Nat.le_mul_of_pos_left xs.length (Nat.mul_pos (Nat.mul_pos (by decide : 0<4) hh) hy)
  omega

theorem pad_count (xs : List α) (Y H : Nat) (P : α → Prop) :
    cnt (pad xs Y H) (holds P) = cnt xs P := by
  unfold pad
  rw [cnt_append,cnt_map]
  have first : cnt xs (fun x => holds P (some x))=cnt xs P :=
    cnt_congr _ (fun _ _ => by simp [holds])
  rw [first]
  suffices ∀ n, cnt (List.replicate n (none : Option α)) (holds P)=0 by rw [this,Nat.add_zero]
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,cnt_cons,ih]; simp [holds]

theorem prob (xs : List α) (P E D : α → Prop) (sub : ∀ x, P x → E x)
    (hz : 0<xs.length) (hy : 0<Y) (hh : 0<H) (hq : 8≤Q)
    (near : cnt xs P=Y) (far : cnt xs E≤Y*H) (deep : Q*cnt xs D≤Y) :
    let space := draws (pad xs Y H) H xs.length
    space.length ≤ 4*cnt space (fun v =>
      Useful (holds P) (holds E) v ∧ ¬Hit (holds D) v) ∧
      Q*cnt space (Hit (holds D)) ≤ 2*space.length := by
  intro space
  have pos := pad_len xs hy hh
  have high : space.length ≤ 2*cnt space (Useful (holds P) (holds E)) := by
    apply abundant _ _ _ _ hz hy hh pos (by rw [pad_count];exact near) (by rw [pad_count,Nat.mul_comm];exact far)
    rintro x ⟨y,eq,h⟩
    exact ⟨y,eq,sub y h⟩
  have low : Q*cnt space (Hit (holds D))≤2*space.length :=
    rare _ _ hz hy hh pos (by rw [pad_count]; exact deep)
  refine ⟨?_,low⟩
  let good v := Useful (holds P) (holds E) (H := H) (Z := xs.length) v ∧ ¬Hit (holds D) v
  have le : cnt space (Useful (holds P) (holds E)) ≤ cnt space good+cnt space (Hit (holds D)) := by
    apply Nat.le_trans _ (cnt_or _ _ _)
    apply cnt_mono
    intro v _ a
    by_cases b : Hit (holds D) v
    · exact Or.inr b
    · exact Or.inl ⟨a,b⟩
  have := Nat.mul_le_mul_right (cnt space (Hit (holds D))) hq
  change space.length ≤ 4*cnt space good
  omega

end PathWeaverFormal.IsolatedSamples
