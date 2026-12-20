import PathWeaverFormal.Roth.Iteration

/-! From intervals to odd cyclic groups of order a power of three. -/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical RothBudget FractionalConflict FiniteTables Sift
noncomputable section
variable {M n : Nat} {A : Nat → Prop}

theorem modulus (h : 0<M) : ∃ k : Nat, 2*M<3^(k+1) ∧ 3^(k+1)≤6*M := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases e : m=0
    · subst m;exact ⟨0,by decide,by decide⟩
    obtain ⟨k,u,v⟩ := ih (by omega)
    by_cases l : 2*(m+1)<3^(k+1)
    · exact ⟨k,l,by omega⟩
    · refine ⟨k+1,?_,?_⟩ <;> rw [Nat.pow_succ 3 (k+1)] <;> omega

theorem third_odd (k : Nat) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

variable [NeZero n]

theorem half_exists (h : n%2=1) (large : 2<n) : ∃ w : G n, w+w=1 := by
  let w : G n := ⟨n/2+1,by omega⟩
  refine ⟨w,Fin.ext ?_⟩
  rw [Fin.val_add]
  change (n/2+1+(n/2+1))%n=1%n
  rw [Nat.mod_eq_sub_mod (by omega : n/2+1+(n/2+1)≥n),show n/2+1+(n/2+1)-n=1 by omega]

private theorem mid (free : ThreeFree M A) {x y z : Nat}
    (hx : x<M) (hy : y<M) (px : A x) (py : A y) (pz : A z)
    (eq : x+y=z+z) : x=z := by
  by_cases e : x<z
  · exact False.elim (free x (z-x) (by omega) (by omega) px
      (by rwa [show x+(z-x)=z by omega]) (by rwa [show x+2*(z-x)=y by omega]))
  by_cases a : y<z
  · exact False.elim (free y (z-y) (by omega) (by omega) py
      (by rwa [show y+(z-y)=z by omega]) (by rwa [show y+2*(z-y)=x by omega]))
  omega

theorem embed (free : ThreeFree M A) (h : 2*M<n) (p : 0<cnt (List.range M) A) :
    ∃ X : Part n, X.xs.length=cnt (List.range M) A ∧ Free X := by
  let xs := pick (List.range M) A
  have l (i) (hi : i ∈ xs) : i<M ∧ A i :=
    ⟨List.mem_range.mp (picked.mp hi).1,(picked.mp hi).2⟩
  have e (i) (hi : i ∈ xs) : (Fin.ofNat n i).val=i := by
    have := (l i hi).1
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
  let X : Part n := {
    xs := xs.map (Fin.ofNat n)
    nd := map_nodup (nodup_pick A List.nodup_range) (by
      intro x hx y hy eq
      have t := congrArg Fin.val eq
      rw [e x hx,e y hy] at t
      exact t)
    pos := by rw [List.length_map];exact p }
  have z (x : G n) (hx : x ∈ X) : x.val<M ∧ A x.val := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [e _ hi]
    exact l _ hi
  refine ⟨X,List.length_map _,?_⟩
  intro x hx y hy t ht eq
  obtain ⟨lx,ax⟩ := z _ hx
  obtain ⟨ly,ay⟩ := z _ hy
  obtain ⟨lt,at1⟩ := z _ ht
  have g := congrArg Fin.val eq
  rw [Fin.val_add,Fin.val_add,Nat.mod_eq_of_lt (show x.val+y.val<n by omega),
    Nat.mod_eq_of_lt (show t.val+t.val<n by omega)] at g
  exact Fin.ext (mid free lx ly ax ay at1 g)

theorem density_iteration : DensityIteration overhead := by
  intro M A b q pm free hb eq size
  obtain ⟨k,h,v⟩ := modulus pm
  let n := 3^(k+1)
  haveI : NeZero n := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3))⟩
  have big : 2<n := by unfold n;omega
  obtain ⟨w,half⟩ := half_exists (third_odd (k+1)) big
  have nz : 0<cnt (List.range M) A := by
    apply Classical.byContradiction
    intro no
    rw [show cnt (List.range M) A=0 by omega,Nat.mul_zero] at size
    omega
  obtain ⟨X,c,fx⟩ := embed free h nz
  obtain ⟨r⟩ := Primitive.exists_root k
  exact r.iterate half ⟨hb,eq⟩ (by omega) fx (by rw [c];omega)

#print axioms density_iteration
end
end PathWeaverFormal.Roth
