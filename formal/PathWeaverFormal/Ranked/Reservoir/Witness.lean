import PathWeaverFormal.Ranked.Reservoir.Pointing

/-!
A row realizing a label supplies a witness. Later samples may obstruct
that witness. Once their positions are exposed, their entries can be
moved into the list of forbidden positions.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {F : List α → List α} {P Q w H : List α} {V : List (List α)}

def trim (P H : List α) := pick H (· ∉ P)

theorem trim_in {i : α} : i∈trim P H ↔ i∈H ∧ i∉P := picked
theorem trim_len (P H : List α) : (trim P H).length ≤ H.length := List.length_filter_le .. 

def RowOK (F : List α → List α) (s : Nat) (P Q v X : List α) :=
  X.Nodup ∧ X.length=s ∧ P⊆X ∧ separate X Q ∧ F X=v ∧ separate X v

def Realizes (F : List α → List α) (s : Nat) (P Q v : List α) :=
  ∃ X, RowOK F s P Q v X

def meets (X v : List α) := ∃ a∈v, a∈X

def deep (F : List α → List α) (s : Nat) (P Q w H v : List α) :=
  Realizes F s (P++w) (Q++trim (P++w) H) v

structure Ready (F : List α → List α) (s k L : Nat) (P Q : List α)
    (V : List (List α)) : Prop where
  pos : 0<V.length
  short : ∀ v∈V, v.length≤L
  free : ∀ v∈V, separate v P
  rich : ∀ w H, w.length≤L → separate w Q → H.length≤k*(L+1) →
    4*cnt V (fun v => ¬deep F s P Q w H v) ≤ V.length
  sparse : ∀ X, X.length≤s → separate X Q →
    8*k*cnt V (meets X) ≤ V.length

def blocked (F : List α → List α) (s : Nat) (P Q w H : List α)
    (A : List (List α)) (Y : List α) :=
  ∀ v∈A, ¬deep F s P Q w (H++A.flatten++Y) v

theorem deep_eq {H' v : List α} (h : ∀ i, i∈H ↔ i∈H') :
    deep F s P Q w H v ↔ deep F s P Q w H' v := by
  simp only [deep,Realizes,RowOK,separate,List.mem_append,trim_in,h]

theorem blocked_eq {A A' : List (List α)} {Y Y' : List α}
    (a : ∀ i, i∈A ↔ i∈A') (b : ∀ j, j∈Y ↔ j∈Y') :
    blocked F s P Q w H A Y ↔ blocked F s P Q w H A' Y' := by
  have c (i : α) : i ∈ H++A.flatten++Y ↔ i∈H++A'.flatten++Y' := by
    simp only [List.mem_append,List.mem_flatten,a,b]
  unfold blocked
  simp only [a,deep_eq (F:=F) (s:=s) (P:=P) (Q:=Q) (w:=w) c]

theorem release {A : List (List α)} {Y v : List α}
    (h : blocked F s P Q w H (v::A) Y) :
    blocked F s P Q w (H++v) A Y := by
  intro u hu f
  apply h u (List.mem_cons_of_mem _ hu)
  rw [List.flatten_cons,← List.append_assoc]
  exact f

theorem drop_pad {A : List (List α)} {Y : List α} {x : α}
    (h : blocked F s P Q w H A (x::Y)) :
    blocked F s P Q w (x::H) A Y := by
  intro u hu f
  apply h u hu
  exact (deep_eq (H':=x::H++A.flatten++Y) (by
    intro a
    simp only [List.mem_append,List.mem_cons]
    grind)).mpr f

theorem obstruction {A : List (List α)} {Y v X : List α}
    (h : blocked F s P Q w H (v::A) Y)
    (ok : RowOK F s (P++w) (Q++trim (P++w) H) v X) :
    0<cnt A (meets X) ∨ 0<cnt Y (· ∈ X) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨nd,e,hp,hq,fx,hv⟩ := ok
  refine h v (List.mem_cons_self ..) ⟨X,nd,e,hp,?_,fx,hv⟩
  intro i hi a
  rcases List.mem_append.mp a with q|q
  · exact hq i hi (List.mem_append_left _ q)
  obtain ⟨m,u⟩ := trim_in.mp q
  rw [List.flatten_cons] at m
  simp only [List.mem_append] at m
  rcases m with ((b|b|b)|b)
  · exact hq i hi (List.mem_append_right _ (trim_in.mpr ⟨b,u⟩))
  · exact hv i hi b
  · obtain ⟨v,hv,b⟩ := List.mem_flatten.mp b
    exact no (Or.inl (cnt_nonzero hv ⟨i,b,hi⟩))
  · exact no (Or.inr (cnt_nonzero b hi))

theorem combine (xs : List α) (ys : List β) (P : α → Prop) (Q : β → Prop)
    (E : List α → List β → Prop)
    (sym : ∀ u u' v v', (∀ a, a∈u ↔ a∈u') → (∀ b, b∈v ↔ b∈v') → (E u v ↔ E u' v'))
    (cover : ∀ u∈words xs l, ∀ v∈words ys r, E u v → 0<cnt u P ∨ 0<cnt v Q)
    (a : 8*l*cnt xs P≤xs.length) (b : 8*r*cnt ys Q≤ys.length)
    (first : ∀ x∈xs, P x → K*mass (words xs (l-1)) (words ys r)
      (fun u v => E (x::u) v)≤xs.length^(l-1)*ys.length^r)
    (second : ∀ y∈ys, Q y → K*mass (words xs l) (words ys (r-1))
      (fun u v => E u (y::v))≤xs.length^l*ys.length^(r-1)) :
    8*K*mass (words xs l) (words ys r) E≤2*(xs.length^l*ys.length^r) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (split_cost _ _ E (fun u => cnt u P)
    (fun v => cnt v Q) cover))
  rw [Nat.mul_add,Nat.two_mul]
  apply Nat.add_le_add
  · apply quarter xs P (fun u => cnt (words ys r) (E u)) _ a first
    intro u u' e
    exact cnt_congr _ (fun v _ => sym _ _ _ _ e (fun _ => Iff.rfl))
  · rw [Nat.mul_comm (xs.length^l)]
    apply quarter ys Q (fun v => cnt (words xs l) (fun u => E u v)) _ b
    · intro y hy q
      have h := second y hy q
      rw [mass_swap,Nat.mul_comm (xs.length^l)] at h
      exact h
    · intro v v' e
      exact cnt_congr _ (fun u _ => sym _ _ _ _ (fun _ => Iff.rfl) e)

theorem charge (xs : List α) (P : α → Prop) (f : α → Nat)
    (few : 4*cnt xs P≤xs.length)
    (all : ∀ x∈xs, K*f x≤B) (most : ∀ x∈xs, ¬P x → 8*K*f x≤2*B) :
    2*K*total xs f≤xs.length*B := by
  have h : total xs (fun x => 8*K*f x) ≤
      total xs (fun x => 2*B+(8*B)*(if P x then 1 else 0)) := by
    apply sum_on
    intro x hx
    rw [Nat.mul_assoc]
    by_cases p : P x
    · rw [ite_eq_left p,Nat.mul_one]
      have := all x hx
      omega
    · rw [ite_eq_right p,Nat.mul_zero]
      have a := most x hx p
      rw [Nat.mul_assoc] at a
      exact a
  rw [total_mul,total_add,total_const,total_mul,←indicator,
    Nat.mul_comm (8*B),Nat.mul_left_comm _ 8,←Nat.mul_assoc 8,
    Nat.mul_left_comm _ 2,Nat.mul_assoc] at h
  have hh := Nat.mul_le_mul_right B few
  rw [Nat.mul_assoc 8 (cnt xs P)] at h
  rw [Nat.mul_assoc 4] at hh
  rw [Nat.mul_assoc]
  omega

end
end PathWeaverFormal.Ranked.Reservoir
