import PathWeaverFormal.Alternating.Fibre

/-! At least three quarters of the maximizing layer have few coordinates close to any relevant dyadic break. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Sift Empirical ProjectionTails

variable {n e r a Q g : Nat}
def marginCost (a Q : Nat) := 16*Q*(a+3)*2^(2*a)
def regular (a e Q : Nat) (x : Point n) :=
  cnt (List.finRange n) (fun i => x i ∈ marks a e) ≤ marginCost a Q

theorem coordinates (opt : Best n e Q r) (hq : 0<Q) (a : Nat) (i : Fin n) :
    2^a*cnt (layer n e r) (fun x => x i ∈ marks a e) ≤
      4*(a+3)*(volume n e r*Q) := by
  let p (z : Int) (x : Point n) := x i=z
  have h (z : Int) (_ : z∈marks a e) :
      (2*side e+1)*cnt (layer n e r) (p z) ≤ volume n e r*Q := by
    have le := opt.expand hq (t:=r+1) (k:=1) (Nat.le_refl _)
    rw [Nat.pow_one] at le
    exact Nat.le_trans (fixed n e r i z) le
  have b := cnt_union _ _ p h
  have l : (fun x : Point n => ∃ z∈marks a e, p z x) =
      (fun x : Point n => x i∈marks a e) := by funext x;simp [p]
  rw [l] at b
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*side e+1 by omega)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  have z := Nat.mul_le_mul_right (volume n e r*Q) (marks_len a e)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))

theorem abundant (opt : Best n e Q r) (hq : 0<Q) (size : n≤2^(3*a)) :
    volume n e r ≤ 2*cnt (layer n e r) (regular a e Q) := by
  let bad (x : Point n) := ¬ regular a e Q x
  let f (x : Point n) := cnt (List.finRange n) (fun i => x i∈marks a e)
  have le := markov (layer n e r) bad f (B:=marginCost a Q)
    (fun x t => Nat.le_of_not_gt (fun h => t (Nat.le_of_lt h)))
  have c := total_mono (List.finRange n) (coordinates opt hq a)
  rw [total_mul,total_const,List.length_finRange,← count_swap _ _ (fun (x : Point n) i =>
      x i ∈ marks a e)] at c
  have top := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left (2^a) le) c)
    (Nat.mul_le_mul_right _ size)
  let M := 2^(3*a)*(4*(a+3)*Q)
  have m : 0<M := Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by omega) hq)
  have b : M*(4*cnt (layer n e r) bad) ≤ M*volume n e r := by
    unfold marginCost at top
    rw [show 2^a*(16*Q*(a+3)*2^(2*a)*cnt (layer n e r) bad)=
      2^(3*a)*(4*(a+3)*Q)*(4*cnt (layer n e r) bad) by
        rw [show 3*a=a+2*a by omega,Nat.pow_add];grind only] at top
    exact Nat.le_trans top (Nat.le_of_eq (by unfold M;ac_rfl))
  have t := Nat.le_of_mul_le_mul_left b m
  have u := cnt_neg (layer n e r) (regular a e Q)
  change 4*cnt (layer n e r) (fun x => ¬regular a e Q x)≤volume n e r at t
  unfold volume at *
  omega

def near (a e Q r : Nat) (v : Point n) :=
  Inside (side e) v ∧ band n e r v ∧ regular a e Q v
def deep (e r : Nat) (v : Point n) :=
  Inside (side e) v ∧ n*weight e+weight e ≤ norm v+r*weight e

noncomputable def supply (n a e Q r : Nat) := cnt (layer n e r) (regular a e Q)
def ratio (g : Nat) := 2*q g
theorem ratio_pos (g : Nat) : 0<ratio g :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))

theorem sparse (opt : Best n e (ratio g) r) (size : n≤2^(3*a)) :
    q g*cnt (box n (side e)) (deep e r) ≤ supply n a e (ratio g) r := by
  cases r with
  | zero =>
    have none : cnt (box n (side e)) (deep e 0)=0 := by
      rw [cnt_congr _ (Q:=fun _ => False) (by
        intro v _
        refine ⟨fun x => ?_,False.elim⟩
        have := le_norm x.1
        have := x.2
        have := weight_pos e;omega),cnt_const];simp
    rw [none,Nat.mul_zero];omega
  | succ r =>
    have l : cnt (box n (side e)) (deep e (r+1))=volume n e r := by
      unfold volume layer
      rw [length_pick]
      apply cnt_congr
      intro v h
      have := mem_box.mp h
      unfold deep band
      rw [Nat.succ_mul];exact ⟨fun x => by have := x.2;omega,fun y => ⟨this,by omega⟩⟩
    rw [l]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (opt.extreme (ratio_pos _)) (abundant opt (ratio_pos _) size)

end PathWeaverFormal.Alternating
