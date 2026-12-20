import PathWeaverFormal.Roth.Chang

/-!
Bohr sets in the chordal metric. A direct bisection of real and imaginary
parts gives the doubling constant 64 per frequency, even with repetitions.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n j : Nat} {X Y : Part n} {u v ρ σ : Real}

private theorem halve (X : Part n) (f : G n → Real)
    (bd : ∀ x ∈ X, u≤f x ∧ f x≤v) :
    ∃ Y : Part n, Y ⊆ X ∧ Loss X Y 1 ∧
      ∃ l r : Real, r-l=(v-u)/2 ∧ ∀ x ∈ Y, l≤f x ∧ f x≤r := by
  let m := (u+v)/2
  let P := fun x => f x≤m
  have c := cnt_neg X.xs P
  have h := X.pos
  by_cases d : X.xs.length≤2*cnt X.xs P
  · let Y := X.keep P (by omega)
    refine ⟨Y,fun _ hx => (Part.kept.mp hx).1,d,u,m,by unfold m;grind only,?_⟩
    intro x hx
    obtain ⟨a,b⟩ := Part.kept.mp hx
    exact ⟨(bd x a).1,b⟩
  · let Q := fun x => ¬P x
    have e : X.xs.length≤2*cnt X.xs Q := by unfold Q;omega
    let Y := X.keep Q (by omega)
    refine ⟨Y,fun _ hx => (Part.kept.mp hx).1,e,m,v,by unfold m;grind only,?_⟩
    intro x hx
    obtain ⟨a,b⟩ := Part.kept.mp hx
    unfold Q P at b
    exact ⟨by grind only,(bd x a).2⟩

private theorem narrow (X : Part n) (f : G n → Real)
    (bd : ∀ x ∈ X, -(2*ρ)≤f x ∧ f x≤2*ρ) :
    ∃ Y : Part n, Y ⊆ X ∧ Loss X Y 3 ∧ ∀ x ∈ Y, ∀ y ∈ Y, f x-f y≤ρ/2 := by
  obtain ⟨A,a,l,_,_,e,h⟩ := halve X f bd
  obtain ⟨B,b,s,_,_,g,k⟩ := halve A f h
  obtain ⟨D,d,t,_,_,i,c⟩ := halve B f k
  refine ⟨D,Part.trans d (Part.trans b a),(l.trans s).trans t,?_⟩
  intro x hx y hy
  have := c x hx
  have := c y hy
  grind only

private theorem small_gap (p : 0≤ρ) (z : C) (a : z.re≤ρ/2) (b : -z.re≤ρ/2)
    (c : z.im≤ρ/2) (d : -z.im≤ρ/2) : z.mag≤ρ := by
  have h := R.mul0 (show 0≤ρ/2-z.re by grind only) (show 0≤ρ/2+z.re by grind only)
  have l := R.mul0 (show 0≤ρ/2-z.im by grind only) (show 0≤ρ/2+z.im by grind only)
  have := R.sq ρ
  apply R.le_sq p
  rw [C.sq_mag,C.norm]
  grind only

namespace Primitive
variable [NeZero n] (r : Primitive n) {Γ Λ : List (G n)} {k x y : G n}

def ball (Γ : List (G n)) (ρ : Real) : Part n :=
  Part.select (fun x => x=0 ∨ ∀ k ∈ Γ, r.gap k x≤ρ) ⟨0,Or.inl rfl⟩

theorem enter (h : ∀ k ∈ Γ, r.gap k x≤ρ) : x ∈ r.ball Γ ρ :=
  Part.selected.mpr (Or.inr h)

theorem bounds (p : 0≤ρ) (h : x ∈ r.ball Γ ρ) (k : G n) (hk : k ∈ Γ) :
    r.gap k x≤ρ := by
  rcases Part.selected.mp h with e|l
  · rw [e,r.gap_zero];exact p
  · exact l k hk

theorem mono_ball (p : 0≤ρ) (le : ρ≤σ) (Γ : List (G n)) :
    r.ball Γ ρ ⊆ r.ball Γ σ :=
  fun _ h => r.enter (fun k hk => le_trans (r.bounds p h k hk) le)

theorem gap_diff (k x y : G n) : r.gap k (x-y)=(r.char k x-r.char k y).mag := by
  have e : r.char k (x-y)-1=(r.char k x-r.char k y)*(r.char k y).conj := by
    rw [r.sub]
    have := C.unitarity (r.mag k y)
    grind only
  rw [gap,e,C.mag_mul,C.mag_conj,r.mag,Semiring.mul_one]

private theorem box (p : 0≤ρ) (k : G n) (h : ∀ x ∈ X, r.gap k x≤2*ρ) :
    ∃ Y : Part n, Y ⊆ X ∧ Loss X Y 6 ∧ ∀ x ∈ Y, ∀ y ∈ Y, r.gap k (x-y)≤ρ := by
  let z := fun x => r.char k x-1
  have b (x) (hx : x ∈ X) : -(2*ρ)≤(z x).re ∧ (z x).re≤2*ρ := by
    have l : (z x).mag≤2*ρ := h _ hx
    have := C.re_le (z x)
    have := C.neg_re_le (z x)
    grind only
  obtain ⟨A,a,l,f⟩ := narrow X (fun x => (z x).re) b
  have c (x) (hx : x ∈ A) : -(2*ρ)≤(z x).im ∧ (z x).im≤2*ρ := by
    have u : (z x).mag≤2*ρ := h _ (a hx)
    have := C.im_le (z x)
    have := C.neg_im_le (z x)
    grind only
  obtain ⟨D,d,t,g⟩ := narrow A (fun x => (z x).im) c
  refine ⟨D,Part.trans d a,l.trans t,?_⟩
  intro x hx y hy
  rw [r.gap_diff,show r.char k x-r.char k y=z x-z y by unfold z;grind only]
  have h1 := f x (d hx) y (d hy)
  have h2 := f y (d hy) x (d hx)
  have h3 := g x hx y hy
  have h4 := g y hy x hx
  apply small_gap p <;> simp only [C.re_sub,C.im_sub] <;> grind only

private theorem cover_box (p : 0≤ρ) (h : X ⊆ r.ball Γ (2*ρ)) :
    ∃ Y : Part n, Y ⊆ X ∧ Loss X Y (6*Γ.length) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x-y ∈ r.ball Γ ρ := by
  induction Γ generalizing X with
  | nil => exact ⟨X,X.self,Loss.refl _,fun _ _ _ _ => r.enter (by simp)⟩
  | cons i Γ ih =>
    have hh (x) (hx : x ∈ X) := r.bounds (by grind only : 0≤2*ρ) (h hx)
    obtain ⟨A,a,l,m⟩ := ih (X:=X) (fun x hx => r.enter
      (fun k hk => hh x hx k (List.mem_cons_of_mem _ hk)))
    obtain ⟨Y,d,t,e⟩ := r.box p i (X:=A) (fun x hx => hh x (a hx) i (List.mem_cons_self ..))
    rw [List.length_cons,Nat.mul_succ]
    refine ⟨Y,Part.trans d a,l.trans t,?_⟩
    intro x hx y hy
    apply r.enter
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · exact e _ hx _ hy
    · exact r.bounds p (m _ (d hx) _ (d hy)) _ h

theorem doubling (Γ : List (G n)) (p : 0≤ρ) :
    Loss (r.ball Γ (2*ρ)) (r.ball Γ ρ) (6*Γ.length) := by
  obtain ⟨Y,_,l,e⟩ := r.cover_box p (Part.self (r.ball Γ (2*ρ)))
  obtain ⟨z,hz,_⟩ := Part.peak (X:=Y) (le_of_eq (Y.avg_const 0).symm)
  let T := Y.image (fun x => x-z) (by intro i j eq;grind only)
  have sub : T ⊆ r.ball Γ ρ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Part.in_image.mp hx
    exact e i hi z hz
  have s := Part.length_le sub
  simp only [T,Part.image,List.length_map] at s
  exact Nat.le_trans l (Nat.mul_le_mul_left _ s)

theorem expand_ball (Γ : List (G n)) (p : 0≤ρ) (j : Nat) :
    Loss (r.ball Γ (dy j*ρ)) (r.ball Γ ρ) (Γ.length*(6*j)) := by
  induction j with
  | zero =>
    rw [dy.zero,Semiring.one_mul,Nat.mul_zero]
    exact Loss.refl _
  | succ j ih =>
    rw [dy.add,dy.one,CommRing.mul_comm (dy j),Semiring.mul_assoc,
      Nat.mul_succ,Nat.mul_add,Nat.mul_comm Γ.length 6,Nat.add_comm _ (6*Γ.length)]
    exact (r.doubling _ (R.mul0 (dy.nn _) p)).trans ih

theorem volume (Γ : List (G n)) (p : 0≤ρ) (large : 2≤dy j*ρ) :
    n ≤ 2^(Γ.length*(6*j))*(r.ball Γ ρ).xs.length := by
  have sub : space n ⊆ (r.ball Γ (dy j*ρ)).xs := by
    intro x _
    apply r.enter
    intro k _
    have l := C.triangle (r.char k x) (-1)
    rw [r.mag,C.mag_neg,C.mag_one,show r.char k x+ -1=r.char k x-1 by grind only] at l
    unfold gap
    grind only
  have le := List.Nodup.length_le_of_subset (List.nodup_finRange n) sub
  rw [List.length_finRange] at le
  exact Nat.le_trans le (r.expand_ball Γ p j)

#print axioms volume
end Primitive
end
end PathWeaverFormal.Roth
