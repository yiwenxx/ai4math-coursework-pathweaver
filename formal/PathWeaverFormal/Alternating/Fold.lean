import PathWeaverFormal.Alternating.EdgeCode

/-! An enlargement of a far shell is encoded by a thicker shell and sparse carries. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Sift Empirical ProjectionTails

variable {a e n C Q r : Nat} {x y : Point n}

def wrap (e : Nat) (v : Int) := (v+side e)%(2*(side e:Int)+1)-side e
def carry (e : Nat) (v : Int) := (v+side e)/(2*(side e:Int)+1)
def folded (e : Nat) (y : Point n) : Point n := fun i => wrap e (y i)
def extra (a Q C : Nat) := exceptionCost a Q C + 2*2^(2*a)

theorem wrap_inside (e : Nat) (v : Int) : (wrap e v).natAbs≤side e := by
  have := Int.emod_lt_of_pos (v+side e) (show 0<2*(side e:Int)+1 by omega)
  have := Int.emod_nonneg (v+side e) (show 2*(side e:Int)+1≠0 by omega)
  unfold wrap; omega

theorem recover (e : Nat) (v : Int) :
    wrap e v+(2*(side e:Int)+1)*carry e v=v := by
  have := Int.emod_add_mul_ediv (v+side e) (2*(side e:Int)+1)
  unfold wrap carry;omega

theorem zero_carry (e : Nat) {v : Int} (h : v.natAbs≤side e) : carry e v=0 :=
  Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem small_carry {u v : Int} (b : u.natAbs≤side e)
    (h : sq (u-v)≤C*weight e) : (carry e v).natAbs≤C+2 := by
  have pos := side_pos e
  have t : (u-v).natAbs≤C*side e := by
    by_cases s : side e ≤ (u-v).natAbs
    · apply Nat.le_of_mul_le_mul_right _ pos
      apply Nat.le_trans (Nat.mul_le_mul_left _ s)
      rwa [Nat.mul_assoc]
    · by_cases z : C=0
      · rw [z,Nat.zero_mul,sq] at h
        have := Nat.eq_zero_of_le_zero h
        rw [Nat.mul_eq_zero] at this
        omega
      · have := Nat.le_mul_of_pos_left (side e) (by omega : 0<C);omega
  have eq : (2*(side e:Int)+1)*carry e v=v-wrap e v := by have := recover e v;omega
  have q := Int.natAbs_sub_le v (wrap e v)
  rw [← eq,Int.natAbs_mul] at q
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show side e≤(2*(side e:Int)+1).natAbs by omega))
  apply Nat.le_trans q
  rw [Nat.mul_add,Nat.mul_comm _ C]
  have := wrap_inside e v;omega

private theorem standard {u v : Int} (hb : u.natAbs≤side e) (hd : (u-v).natAbs<width a e)
    (hy : v.natAbs≤side e) :
    sq u ≤ sq (wrap e v)+ 2*side e*(width a e-1) := by
  have eq := recover e v
  rw [zero_carry e hy, Int.mul_zero,Int.add_zero] at eq
  rw [eq]
  unfold sq
  by_cases s : u.natAbs≤v.natAbs
  · exact Nat.le_trans (Nat.mul_le_mul s s) (Nat.le_add_right _ _)
  let d := u.natAbs-v.natAbs
  have le : (u.natAbs+v.natAbs)*d≤2*side e*(width a e-1) :=
    Nat.mul_le_mul (by omega) (by unfold d;omega)
  have hu : u.natAbs=v.natAbs+d := by unfold d;omega
  rw [hu] at le ⊢
  grind only

private theorem cost_sum (size : n≤2^(3*a)) :
    n*(2*side e*(width a e-1)) ≤ 2*2^(2*a)*weight e := by
  by_cases l : a≤e
  · apply Nat.le_trans (Nat.mul_le_mul size (Nat.mul_le_mul_left (2*side e) (Nat.sub_le _ _)))
    rw [show 3*a=2*a+a by omega,Nat.pow_add,weight]
    calc
      _ = 2*2^(2*a)*(side e*(width a e*2^a)) := by ac_rfl
      _ = _ := by rw [width_mul l]
    all_goals exact Nat.le_refl _
  · simp [width,show e-a=0 by omega]

theorem thicker (size : n≤2^(3*a)) (hx : near a e Q r x) (h : dist x y≤C*weight e) :
    folded e y ∈ layer n e (r+extra a Q C) := by
  refine in_layer.mpr ⟨fun i => wrap_inside _ _,?_⟩
  let P := exceptional a e x y
  have le (i : Fin n) :
      sq (x i) ≤ sq (folded e y i)+2*side e*(width a e-1)+
        weight e*(@ite Nat (P i) (propDecidable _) 1 0) := by
    by_cases b : P i
    · rw [ite_eq_left b,Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul (hx.1 i) (hx.1 i)) (Nat.le_add_left _ _)
    · have t : (x i-y i).natAbs<width a e := Nat.lt_of_not_ge (fun q => b (Or.inr q))
      have hy := (stable (hx.1 i) (fun g => b (Or.inl g)) t).1
      rw [ite_eq_right b,Nat.mul_zero,Nat.add_zero]
      exact standard (hx.1 i) t hy
  have k := total_mono (List.finRange n) le
  rw [total_add,total_add,total_const,List.length_finRange,total_mul,← indicator _ P] at k
  have q : norm x ≤ norm (folded e y)+2*2^(2*a)*weight e+weight e*exceptionCost a Q C :=
    Nat.le_trans k (Nat.add_le_add (Nat.add_le_add_left (cost_sum size) _)
      (Nat.mul_le_mul_left _ (small_exception hx.2.2 h)))
  have j := hx.2.1
  unfold band extra at *
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm (exceptionCost ..)]
  omega

end PathWeaverFormal.Alternating
