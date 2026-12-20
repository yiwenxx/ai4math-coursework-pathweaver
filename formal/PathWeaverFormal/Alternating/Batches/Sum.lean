import PathWeaverFormal.Alternating.Batches.Index

/-! For a successful draw all but one summand agree. Only one copy of
the descendant alphabet is charged, regardless of the sample length. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread IsolatedSamples Sift

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {V' w' g' : Nat}

def checksum (e : r≤2^h) (x : Fin r → Fin V) : Fin (2^h*V+1) :=
  ⟨total (List.finRange r) (fun i => (x i).val),Nat.lt_succ_of_le (by
    apply Nat.le_trans (total_mono _ (g:=fun _ => V) (fun i => Nat.le_of_lt (x i).isLt))
    rw [total_const,List.length_finRange]
    exact Nat.mul_le_mul_right _ e)⟩

theorem checksum_eq {x y : Fin r → Fin V} {e : r≤2^h} {a : Fin r}
    (eq : checksum e x=checksum e y) (same : ∀ j, a≠j → x j=y j) : x a=y a := by
  have z := congrArg (@Fin.val (2^h*V+1)) eq
  let f (j) := (x j).val
  let q (j) := (y j).val
  change total (List.finRange r) f = total (List.finRange r) q at z
  obtain ⟨u,v,iv⟩ := List.append_of_mem (List.mem_finRange a)
  have nd := List.nodup_finRange r
  rw [iv,List.nodup_append] at nd
  have b : total u f=total u q := sum_eq _ _ _ (fun j hj =>
    congrArg Fin.val (same j (fun h => nd.2.2 j hj a (List.mem_cons_self ..) h.symm)))
  have c : total v f=total v q := sum_eq _ _ _ (fun j hj =>
    congrArg Fin.val (same j (fun h => (List.nodup_cons.mp nd.2.1).1 (h ▸ hj))))
  have aux (w u : List (Fin r)) (f : Fin r → Nat) :
      total (w++u) f=total w f+total u f := by simp [total]
  rw [iv,aux,aux,total_cons,total_cons,b,c] at z
  exact Fin.ext (show f a=q a by omega)

def capture (pv : 0<V) (e : r≤2^h) (x : Fin r → Fin V) : Fin (V^2^h) :=
  (word r x).castLE (Nat.pow_le_pow_right pv e)

theorem capture_eq {x y : Fin r → Fin V} {e : r≤2^h} {pv : 0<V}
    (eq : capture pv e x=capture pv e y) : x=y :=
  word_inj r (Fin.ext (congrArg (@Fin.val (V^2^h)) eq))

def combine (h V V' : Nat) := V^(2^h)*(2^h*V'+1)

def message (p : 0<w) (pv : 0<V) (I : Fin w → Fin V) (J : Fin w → Fin w' → Fin V')
    (a : Fin (packSize w h)) (l : Fin w') : Fin (combine h V V') :=
  let e : 2^(mode a).val≤2^h := Nat.pow_le_pow_right (by decide) (by omega)
  join (capture pv e (fun i => I (draw p a i)))
    (checksum e (fun i => J (draw p a i) l))

def ticket (p : 0<w) (P : Fin w → Prop) (T : Fin w → Fin w' → Prop)
    (a : Fin (packSize w h)) (l : Fin w') :=
  ∃ i, P (draw p a i) ∧ (∀ j, P (draw p a j) → i=j) ∧ T (draw p a i) l

theorem ticket_dense (p : 0<w) {P : Fin w → Prop} {T : Fin w → Fin w' → Prop}
    (good : Dense (2^h) P) (dense : ∀ j, Dense g' (T j)) :
    Dense ((h+1)*8*g') (fun i : Fin (packSize w h*w') =>
      ticket p P T (unpair i).1 (unpair i).2) := by
  let S (a : Fin (packSize w h)) := Isolated P P (draw p a)
  let U (a : Fin (packSize w h)) (l : Fin w') := S a → ticket p P T a l
  have u (a) : Dense g' (U a) := by
    by_cases q : S a
    · obtain ⟨i,t,y⟩ := q
      exact Nat.le_trans (dense (draw p a i)) (Nat.mul_le_mul_left _
        (cnt_mono (fun _ _ x _ => ⟨i,t,y,x⟩)))
    · exact Nat.le_trans (dense ⟨0,p⟩) (Nat.mul_le_mul_left _
        (cnt_mono (fun _ _ _ b => False.elim (q b))))
  exact Nat.le_trans (whole S U (index_row p good) u) (Nat.mul_le_mul_left _
    (cnt_mono (fun _ _ x => x.2 x.1)))

theorem distinguish (p : 0<w) (pv : 0<V) {I I' : Fin w → Fin V}
    {A A' : Fin w → Fin w' → Fin V'} {P : Fin w → Prop} {T : Fin w → Fin w' → Prop}
    (onPath : ∀ i, I i=I' i → P i → ∀ l, T i l → A i l≠A' i l)
    (offPath : ∀ i, I i=I' i → ¬P i → ∀ l, A i l=A' i l)
    {a : Fin (packSize w h)} {l : Fin w'} (t : ticket p P T a l) :
    message p pv I A a l ≠ message p pv I' A' a l := by
  intro eq
  obtain ⟨x,y⟩ := join_inj eq
  have e := capture_eq x
  obtain ⟨i,u,one,th⟩ := t
  apply onPath _ (congrFun e i) u _ th
  exact checksum_eq (a:=i) y (fun j ne => offPath _ (congrFun e j) (fun h => ne (one j h)) l)

end
end Batches
end PathWeaverFormal.Alternating
