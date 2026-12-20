import PathWeaverFormal.Roth.Restart.Stage

/-! Termination of the outer density increments, keeping the linear rank charge throughout. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b q g k e M : Nat} {a y : Real}

private def Account (q g : Nat) (a : Real) := dy g≤(dy (q^2)*a)^(65536:Nat)

private theorem total_gain (p : 0≤a) (u : a≤1) (h : Account q g a) : g≤65536*q^2 := by
  have l := R.mulL u (dy.nn (q^2))
  rw [Semiring.mul_one] at l
  have z := le_trans h (R.pow_le (R.mul0 (dy.nn _) p) l 65536)
  rw [← dy.mul,dy.le_iff] at z
  omega

private theorem combine (h : Account q g a) (l : Lift k a y) : Account q (k+g) y := by
  unfold Account at h ⊢
  rw [dy.add]
  rw [CommSemiring.mul_pow] at h ⊢
  apply le_trans (R.mulL h (dy.nn k))
  rw [← Semiring.mul_assoc,CommRing.mul_comm (dy k),Semiring.mul_assoc]
  exact R.mulL l (R.pow0 (dy.nn _) _)


def volumeCost (b : Nat) := 2^(460+320*b-8*stopAt b)

private theorem elapsed (p : 8≤b)
    (pay : g≤65536*base b^2) (sc : e≤duration b*g) :
    6*(e+2*step (4*b)+2)≤2^(60+4*stopAt b+64*b) := by
  have s : step (4*b)≤2048*b := by unfold step;omega
  have a : duration b≤2^20*(b*b) := by
    have l : 6+256*b≤512*b := by omega
    rw [duration,delay,← Nat.add_mul]
    exact Nat.le_trans (Nat.mul_le_mul l s) (Nat.le_of_eq (by grind only))
  have m := Nat.le_trans sc (Nat.mul_le_mul a pay)
  rw [show 2^20*(b*b)*(65536*base b^2)=2^36*((b*b)*base b^2) by grind only] at m
  have u : b≤b*b := Nat.le_mul_of_pos_right _ (by omega)
  have t := Nat.le_mul_of_pos_right (b*b) (Nat.pow_pos (n:=2) (base_pos b))
  apply Nat.le_trans (by omega : 6*(e+2*step (4*b)+2)≤2^40*((b*b)*base b^2))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (budget b) (budget b))))
  simp only [base,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem terminal {d : Nat} (p : 8≤b)
    (len : d≤1+charge b*g) (pay : g≤65536*base b^2)
    (sc : e≤duration b*g) :
    overhead*base b^2+d*(6*(e+2*step (4*b)+2)) ≤ volumeCost b := by
  have u := stop_le b
  have l : d≤2^(397+256*b-12*stopAt b) := by
    have a := Nat.le_trans len (Nat.add_le_add_left (Nat.mul_le_mul_left _ pay) _)
    have e : charge b*(65536*base b^2)=2^(396+256*b-12*stopAt b) := by
      simp only [charge,base,show 65536=2^16 by decide,← Nat.pow_mul,← Nat.pow_add]
      congr 1;omega
    rw [e] at a
    rw [show 397+256*b-12*stopAt b=396+256*b-12*stopAt b+1 by omega,Nat.pow_succ]
    have := Nat.two_pow_pos (396+256*b-12*stopAt b)
    omega
  have a := Nat.mul_le_mul l (elapsed p pay sc)
  have low : overhead*base b^2≤2^(459+320*b-8*stopAt b) := by
    simp only [overhead,base,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Nat.pow_add] at a
  have k := Nat.le_trans a (Nat.pow_le_pow_right (by decide)
    (show (397+256*b-12*stopAt b)+(60+4*stopAt b+64*b)≤459+320*b-8*stopAt b by omega))
  rw [volumeCost,show 460+320*b-8*stopAt b=459+320*b-8*stopAt b+1 by omega,Nat.pow_succ 2]
  omega

variable [NeZero n] {r : Primitive n} {w : G n} {Γ : List (G n)} {A : Part n}

def Terminal (b cost extra vol : Nat) :=
  ∀ {e d g : Nat}, d≤1+cost*g → g≤65536*base b^2 → e≤(6*step (4*b)+extra)*g →
    overhead*base b^2+d*(6*(e+2*step (4*b)+2))≤vol

variable {cost extra vol : Nat}

private theorem process (method : Method r b cost extra) (last : Terminal b cost extra vol)
    (room0 : cost≤charge b) (half : w+w=1) (p : 8≤b) (mn : M≤n)
    (P : r.Reg Γ (4*b) e) (ab : A ⊆ P.B) (free : Free A)
    (dense : 2≤dy (base b^2)*rel A P.B)
    (ac : Account (base b) g (rel A P.B)) (len : Γ.length≤1+cost*g)
    (sc : e≤(6*step (4*b)+extra)*g)
    (fuel : Nat) (time : 65536*base b^2<g+fuel) :
    M≤2^vol := by
  induction fuel generalizing e Γ A g with
  | zero =>
    have := total_gain (rel.nn _ _) (rel.unit ab) ac
    omega
  | succ k ih =>
    have bill := total_gain (rel.nn _ _) (rel.unit ab) ac
    have room := Nat.le_trans len (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul room0 bill) _) (capacity p))
    rcases stage_with P method half p room ab free dense with stop|more
    · exact Nat.le_trans (Nat.le_trans mn stop)
        (Nat.pow_le_pow_right (by decide) (last len bill sc))
    obtain ⟨x,j,Λ,Q,X,px,jle,l,sub,f,u⟩ := more
    have next := le_trans dense (R.mulL (u.improve (rel.nn _ _) (rel.nn _ _)) (dy.nn _))
    apply ih Q sub f next (combine ac u)
    · rw [Nat.mul_add];omega
    · rw [Nat.mul_add]
      have := Nat.le_mul_of_pos_right (6*step (4*b)+extra) px
      omega
    · omega

theorem iterate_with (r : Primitive n) (method : Method r b cost extra) (last : Terminal b cost extra vol)
    (room0 : cost≤charge b) (half : w+w=1) (hb : 8≤b) (mn : M≤n)
    (free : Free A) (size : 2*n≤2^(base b^2)*A.xs.length) : M≤2^vol := by
  have p := scale hb
  have l : ([0] : List (G n)).length≤base b^20 := Nat.pow_pos p.pos
  obtain ⟨P⟩ := p.regular r l 0
  have sub : A ⊆ P.B := by
    intro x _
    apply r.enter
    intro k hk
    rw [List.mem_singleton.mp hk,Primitive.gap,r.trivial,show (1:C)-1=0 by grind only,C.mag_zero]
    exact P.rn
  have den : 2≤dy (base b^2)*rel A P.B := by
    have h := List.Nodup.length_le_of_subset P.B.nd
      (show P.B.xs ⊆ space n from fun _ _ => List.mem_finRange _)
    rw [List.length_finRange] at h
    have c := dy.upper (Nat.le_trans (Nat.mul_le_mul_left 2 h) size)
    rw [Semiring.natCast_mul] at c
    apply R.cancelL P.B.sp
    rw [← Semiring.mul_assoc,CommRing.mul_comm P.B.size (dy _),Semiring.mul_assoc,rel.cancel,
      CommRing.mul_comm P.B.size 2]
    exact c
  have one : (1:Real)≤dy (base b^2)*rel A P.B := le_trans (by grind only) den
  have bill : Account (base b) 0 (rel A P.B) := by
    rw [Account,dy.zero]
    exact R.one_le_pow one _
  exact process method last room0 half hb mn P sub free den bill (by simp) (by simp)
    (65536*base b^2+1) (by simp)

theorem iterate (r : Primitive n) (half : w+w=1) (hb : 8≤b) (mn : M≤n)
    (free : Free A) (size : 2*n≤2^(base b^2)*A.xs.length) : M≤2^volumeCost b :=
  iterate_with r old_method (fun l h s => terminal hb l h s) (Nat.le_refl _)
    half hb mn free size

end
end PathWeaverFormal.Roth.Restart
