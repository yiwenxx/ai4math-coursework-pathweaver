import PathWeaverFormal.Roth.Real

/-!
Bisection on rational intervals. We use the intermediate value property
only for polynomials taking rational values on rational inputs.
-/
namespace PathWeaverFormal.Roth.Real
open Std Lean.Grind Classical
noncomputable section

theorem le_of_bound {a : Seq} {y : Real} (h : ∀ i, rat (a.val i) ≤ y) :
    lim a≤y := by
  obtain ⟨b,rfl⟩ := surj y
  rw [le_lim]
  rintro ⟨r,p,n,s⟩
  obtain ⟨m,t⟩ := b.small (r/2) (by grind only)
  apply le_lim.mp (h (n+m))
  refine ⟨r/2,by grind only,m,fun j hj => ?_⟩
  have l := (t j hj (n+m) (by omega)).1
  have := s (n+m) (by omega)
  change b.val j+r/2≤a.val (n+m)
  grind only

theorem bound_of_le {a : Seq} {y : Real} (h : ∀ i, y ≤ rat (a.val i)) :
    y≤lim a := by
  obtain ⟨b,rfl⟩ := surj y
  rw [le_lim]
  rintro ⟨r,p,n,s⟩
  obtain ⟨m,t⟩ := b.small (r/2) (by grind only)
  apply le_lim.mp (h (n+m))
  refine ⟨r/2,by grind only,m,fun j hj => ?_⟩
  have l := (t j hj (n+m) (by omega)).2
  have := s (n+m) (by omega)
  change a.val (n+m)+r/2≤b.val j
  grind only

theorem bounded (x : Real) : ∃ b : Rat, 1≤b ∧ x ≤ rat b := by
  obtain ⟨a,rfl⟩ := surj x
  obtain ⟨k,p,h⟩ := a.bounded
  refine ⟨1+k,by grind only,le_of_eventual (y := Seq.const (1+k)) ?_⟩
  refine h.map (fun i t => ?_)
  change a.val i≤1+k
  unfold Close at t
  grind only

def RationalPoly (f : Real → Real) :=
  ∀ x : Seq, ∃ y : Seq, f (lim x)=lim y ∧ ∀ i, f (rat (x.val i))=rat (y.val i)

theorem RationalPoly.id : RationalPoly (fun x => x) := fun x => ⟨x,rfl,fun _ => rfl⟩
theorem RationalPoly.const (a : Rat) : RationalPoly (fun _ => rat a) :=
  fun _ => ⟨Seq.const a,rfl,fun _ => rfl⟩

theorem RationalPoly.mul {f g : Real → Real} (a : RationalPoly f) (b : RationalPoly g) :
    RationalPoly (fun x => f x*g x) := by
  intro x
  obtain ⟨y,e,t⟩ := a x
  obtain ⟨z,d,s⟩ := b x
  exact ⟨y.mul z,by dsimp only;rw [e,d,mul_lim],fun i => by dsimp only;rw [t,s,← rat_mul];rfl⟩

theorem RationalPoly.sub {f g : Real → Real} (a : RationalPoly f) (b : RationalPoly g) :
    RationalPoly (fun x => f x-g x) := by
  intro x
  obtain ⟨y,e,t⟩ := a x
  obtain ⟨z,d,s⟩ := b x
  refine ⟨y.add z.neg,by dsimp only;rw [e,d,Ring.sub_eq_add_neg,neg_lim,add_lim],fun i => ?_⟩
  dsimp only
  rw [t,s,← rat_sub]
  exact congrArg rat (Rat.sub_eq_add_neg _ _)

private def bisect (f : Real → Real) (y : Real) (a b : Rat) : Nat → Rat × Rat
  | 0 => (a,b)
  | n+1 =>
    let p := bisect f y a b n
    let c := (p.1+p.2)/2
    if f (rat c)≤y then (c,p.2) else (p.1,c)

private theorem nested {f : Real → Real} {a b : Rat} {y : Real} (ab : a≤b)
    (l : f (rat a)≤y) (r : y≤f (rat b)) :
    let t := bisect f y a b
    ∀ i, (t i).1≤(t i).2 ∧ f (rat (t i).1)≤y ∧ y≤f (rat (t i).2) ∧
    2^i*((t i).2-(t i).1)=b-a ∧
    ∀ j, j≤i → (t j).1≤(t i).1 ∧ (t i).2≤(t j).2 := by
  intro t i
  induction i with
  | zero =>
    refine ⟨ab,l,r,by simp [t,bisect,Rat.one_mul],fun j hj => ?_⟩
    have : j=0 := by omega
    subst j
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ i ih =>
    obtain ⟨lo,u,v,width,mono⟩ := ih
    have step : t (i+1)=
        if f (rat (((t i).1+(t i).2)/2))≤y then (((t i).1+(t i).2)/2,(t i).2)
        else ((t i).1,((t i).1+(t i).2)/2) := by unfold t;rw [bisect]
    have facts : (t i).1≤(t (i+1)).1 ∧ (t (i+1)).2≤(t i).2 ∧
        (t (i+1)).1≤(t (i+1)).2 ∧ f (rat (t (i+1)).1)≤y ∧ y≤f (rat (t (i+1)).2) ∧
        2^(i+1)*((t (i+1)).2-(t (i+1)).1)=b-a := by
      rw [step,Semiring.pow_succ]
      split <;> simp only <;> grind only
    obtain ⟨h1,h2,w,v1,v2,h3⟩ := facts
    refine ⟨w,v1,v2,h3,fun j hj => ?_⟩
    by_cases e : j=i+1
    · subst j;exact ⟨Rat.le_refl,Rat.le_refl⟩
    · have := mono j (by omega)
      grind only

private theorem small {r : Rat} (hr : 0<r) (b : Rat) :
    ∃ n : Nat, b≤2^n*r := by
  let n := (b/r).ceil.toNat
  have le : b/r ≤ (n:Rat) := by
    apply Rat.le_trans Rat.le_ceil
    rw [← Rat.intCast_natCast,Rat.intCast_le_intCast]
    unfold n
    omega
  have pow : (n:Rat) ≤ 2^n := by
    change (n:Rat) ≤ (↑(2:Nat):Rat)^n
    rw [← Rat.natCast_pow,Rat.natCast_le_natCast]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨n,?_⟩
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans le pow) (Rat.le_of_lt hr)
  rwa [Rat.div_mul_cancel (by grind only : r≠0)] at this


theorem between {f : Real → Real} {a b : Rat} {y : Real} (poly : RationalPoly f)
    (ab : a≤b) (l : f (rat a)≤y) (r : y≤f (rat b)) :
    ∃ x : Real, rat a≤x ∧ x≤rat b ∧ f x=y := by
  let t := bisect f y a b
  have holds := nested ab l r
  have limit (p : Rat) (hp : 0<p) : ∃ n, (t n).2≤(t n).1+p := by
    obtain ⟨n,h⟩ := small hp (b-a)
    refine ⟨n,?_⟩
    have pos : 0<(2:Rat)^n := by
      change 0<(↑(2:Nat):Rat)^n
      rw [← Rat.natCast_pow]
      have := Rat.natCast_le_natCast.mpr (show 1≤2^n from Nat.two_pow_pos _)
      change (1:Rat)≤_ at this
      grind only
    have width : 2^n*((t n).2-(t n).1)=b-a := (holds n).2.2.2.1
    have := Rat.le_of_mul_le_mul_left (Rat.le_trans (by rw [width];exact Rat.le_refl : 2^n*((t n).2-(t n).1)≤b-a) h) pos
    grind only
  have inside (i j) (h : i≤j) :
      (t i).1≤(t j).1 ∧ (t j).1≤(t j).2 ∧ (t j).2≤(t i).2 :=
    ⟨((holds j).2.2.2.2 i h).1,(holds j).1,((holds j).2.2.2.2 i h).2⟩
  let u : Seq := ⟨fun i => (t i).1,by
    intro p hp
    obtain ⟨n,h⟩ := limit p hp
    refine ⟨n,fun i hi j hj => ?_⟩
    have := inside n i hi
    have := inside n j hj
    unfold Close
    grind only⟩
  let w : Seq := ⟨fun i => (t i).2,by
    intro p hp
    obtain ⟨n,h⟩ := limit p hp
    refine ⟨n,fun i hi j hj => ?_⟩
    have := inside n i hi
    have := inside n j hj
    unfold Close
    grind only⟩
  have eq : lim u=lim w := by
    apply Quotient.sound
    change Seq.Equiv u w
    intro p hp
    obtain ⟨n,h⟩ := limit p hp
    refine ⟨n,fun i hi => ?_⟩
    have := inside n i hi
    change Close p (t i).1 (t i).2
    unfold Close
    grind only
  refine ⟨lim u,bound_of_le (fun i => rat_le.mpr (inside 0 i (by omega)).1),
    le_of_bound (fun i => rat_le.mpr
      (Rat.le_trans (inside 0 i (by omega)).2.1 (inside 0 i (by omega)).2.2)),?_⟩
  apply Std.le_antisymm
  · obtain ⟨z,e,h⟩ := poly u
    rw [e]
    exact le_of_bound (fun i => (h i) ▸ (holds i).2.1)
  · obtain ⟨z,e,h⟩ := poly w
    rw [eq,e]
    exact bound_of_le (fun i => (h i) ▸ (holds i).2.2.1)

theorem square_root {y : Real} (pos : 0≤y) : ∃ x : Real, 0≤x ∧ x*x=y := by
  obtain ⟨b,p,h⟩ := bounded y
  have lo : (1:Real)≤rat b := rat_le.mpr p
  have up : y ≤ rat b * rat b := by
    have := OrderedRing.mul_le_mul_of_nonneg_right lo (by grind only : 0≤rat b)
    grind only
  obtain ⟨x,l,_,e⟩ := between (RationalPoly.id.mul RationalPoly.id)
    (by grind only : (0:Rat)≤b) (y := y) (by change 0*0≤y;grind only) up
  exact ⟨x,l,e⟩

def sqrt (x : Real) : Real :=
  if p : 0≤x then choose (square_root p) else 0

theorem sqrt_nonneg (x : Real) : 0≤sqrt x := by
  unfold sqrt
  split
  · rename_i p
    exact (choose_spec (square_root p)).1
  · exact le_refl _

theorem sqrt_sq {x : Real} (p : 0≤x) : sqrt x * sqrt x=x := by
  rw [sqrt,dite_eq_left p]
  exact (choose_spec (square_root p)).2

/-- The increasing branch of the triple angle polynomial. The input and
output are twice the real part, so no division enters the bisection. -/
theorem third {y : Real} (lo : -2≤y) (hi : y≤2) :
    ∃ x : Real, 1≤x ∧ x≤2 ∧ x*x*x-3*x=y := by
  have f := ((RationalPoly.id.mul RationalPoly.id).mul RationalPoly.id).sub
    ((RationalPoly.const 3).mul RationalPoly.id)
  exact between f (by decide : (1:Rat)≤2)
    (by change (1:Real)*1*1-3*1≤y;grind only)
    (by change y≤(2:Real)*2*2-3*2;grind only)

#print axioms square_root
#print axioms third
end
end PathWeaverFormal.Roth.Real
