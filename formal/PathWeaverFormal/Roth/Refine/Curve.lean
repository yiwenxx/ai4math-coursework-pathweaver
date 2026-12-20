import PathWeaverFormal.Roth.Refine.Bend

/-! Selecting the width by dividing by the local derivative in integer units. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {A C D E I J K R S V d e i j v q W : Nat} {Z : Nat → Nat}

theorem keep_height (h : Wins Z A C (R*A) D d) (pa : 0<A)
    (start : A≤Z E) (he : E≤D) (cost : 256*E≤R) (large : 256≤R) :
    7*A≤8*Z d := by
  apply Nat.le_of_not_ge
  intro no
  let I := A+Z d
  have pi : 0<I := Nat.add_pos_left pa _
  have il : 8*I≤15*A := by unfold I;omega
  have q := h E he
  have u := Nat.mul_le_mul_left C (show Z d≤Z E by omega)
  have g := Nat.mul_div_le (R*A) (A+Z E)
  have f := Nat.mul_le_mul_right (R*A/(A+Z E)) (show 2*A≤A+Z E by omega)
  rw [Nat.mul_assoc,Nat.mul_comm A] at f
  have v : 2*(R*A/(A+Z E))≤R := by
    apply Nat.le_of_mul_le_mul_right _ pa
    rw [Nat.mul_assoc];omega
  have w : 2*(R*A/I)≤R+2*E := by unfold I;omega
  have less : R*A<I*(R*A/I+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_lt (R*A) pi
    have := Nat.div_add_mod (R*A) I
    omega
  have z := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left less (by decide : 0<8))
    (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ il)
  rw [← Nat.mul_assoc 8 R,Nat.mul_assoc 15,Nat.mul_comm A] at z
  have y := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc 15];exact z :
    8*R*A<15*(R*A/I+1)*A)
  omega

theorem choose_width (pa : 0<I) (ps : 0<S) (pv : 0<V)
    (high : 8*S*V*(I*I) ≤ C*(I*I)+K) :
    ∃ v, V≤v ∧ 8*(S*v)*(I*I) ≤ C*(I*I)+K ∧ C*(I*I)+K≤16*(S*v)*(I*I) := by
  let t := 8*S*(I*I)
  let z := C*(I*I)+K
  have pt : 0<t := Nat.mul_pos (Nat.mul_pos (by decide) ps) (Nat.mul_pos pa pa)
  let v := z/t
  have le : V≤v := by
    apply (Nat.le_div_iff_mul_le pt).mpr
    exact Nat.le_trans (Nat.le_of_eq (by unfold t;ac_rfl)) high
  refine ⟨v,?_⟩
  have g : t*v≤z := Nat.mul_div_le _ _
  have u := Nat.div_add_mod z t
  have p := Nat.mod_lt z pt
  change t*v+z%t=z at u
  have self := Nat.le_mul_of_pos_right t (by omega : 0<v)
  refine ⟨le,?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (by unfold t;grind only)) g
  rw [show 16*(S*v)*(I*I)=2*(t*v) by unfold t;grind only]
  change z≤_
  omega

theorem curve (inc : ∀ i j, i≤j → Z i≤Z j)
    (pa : 0<A) (ps : 0<S) (pv : 0<V) (large : 256≤R)
    (cost : 256*E≤R) (start : A≤Z E) (low : 8*R≤D) (top : D≤256*R)
    (charge : C*(A+Z D)≤R)
    (minw : ∀ i, i≤Z D → 8*S*V*((A+i)*(A+i)) ≤ C*((A+i)*(A+i))+R*A) :
    ∃ d v, V≤v ∧ Bend Z A D (S*v) d := by
  obtain ⟨d,dd,h⟩ := best Z A C (R*A) D
  have height := keep_height h pa start (by omega) cost large
  let I := A+Z d
  have pi : 0<I := Nat.add_pos_left pa _
  have bounded := Nat.le_trans (Nat.mul_le_mul_left C (Nat.add_le_add_left (inc d D dd) A)) charge
  have c : C*I≤R := bounded
  obtain ⟨v,le,lo,hi⟩ := choose_width pi ps pv (minw _ (inc d D dd))
  let W := S*v
  have pw : 0<W := Nat.mul_pos ps (Nat.lt_of_lt_of_le pv le)
  have dw : d+I*W≤D := by
    have l₁ := Nat.le_trans lo
      (Nat.add_le_add (by rw [← Nat.mul_assoc C];exact Nat.mul_le_mul_right I c)
        (Nat.mul_le_mul_left R (show A≤I by unfold I;omega)) :
        C*(I*I)+R*A ≤ R*I+R*I)
    rw [← Nat.mul_assoc _ I I,← Nat.add_mul] at l₁
    have l := Nat.le_of_mul_le_mul_right l₁ pi
    rw [Nat.mul_assoc 8] at l
    have h1 := h E (by omega)
    have z := Nat.mul_div_le (R*A) (A+Z E)
    have a := Nat.mul_le_mul_right (R*A/(A+Z E)) (Nat.le_add_right A (Z E))
    have g : R*A/(A+Z E) ≤ R := Nat.le_of_mul_le_mul_left (Nat.le_trans a
      (Nat.le_trans z (Nat.le_of_eq (Nat.mul_comm _ _)))) pa
    change C*(A+Z d)≤R at c
    rw [Nat.mul_add] at c
    have slack := Nat.zero_le (R*A/(A+Z d))
    unfold W;rw [Nat.mul_comm I]
    omega
  refine ⟨d,v,le,height,?_,dw,?_,?_⟩
  · have g := Nat.mul_le_mul_right A top
    rw [Nat.mul_assoc 256] at g
    rw [Nat.mul_assoc 16] at hi
    change D*A≤4096*(S*v*(I*I))
    omega
  · intro q pq cut
    exact forward h pa lo pw pq cut (Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right W (by unfold I;omega : q≤I)) d) dw)
  · intro q e cut room
    exact backward h pa inc hi (by omega) cut room

end
end PathWeaverFormal.Roth.Restart.Refine
