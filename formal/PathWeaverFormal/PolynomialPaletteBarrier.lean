import PathWeaverFormal.FinFieldInstances

/-!
# Actual palette size for polynomial mirror separators

We count colors in a covering list, not coordinates of the output. Linear
combinations of degree-d observables compress a palette of size C into k
field elements if C² < p^k. The two mirror tests then give a polynomial
supported only at zero, where finite differences force degree D(p-1).
-/
namespace PathWeaverFormal.PolynomialPaletteBarrier
open Lean.Grind PrimeResidues
attribute [local instance] Semiring.natCast
abbrev Vec (K : Type) (D : Nat) := Fin D → K

variable {K : Type} [Field K] {D : Nat}

/-- Total degree at most d, given by an arithmetic expression over the field. -/
inductive Poly : Nat → (Vec K D → K) → Prop where
  | const (a : K) : Poly 0 (fun _ => a)
  | coord (i : Fin D) : Poly 1 (fun x => x i)
  | add {d f g} : Poly d f → Poly d g → Poly d (fun x => f x + g x)
  | mul {d e f g} : Poly d f → Poly e g → Poly (d+e) (fun x => f x * g x)
  | raise {d e f} : Poly d f → d≤e → Poly e f

variable {d e : Nat} {f g : Vec K D → K}

theorem Poly.constant (a : K) : Poly (D := D) d (fun _ => a) :=
  .raise (.const a) (Nat.zero_le _)

theorem Poly.scale (h : Poly d f) (a : K) : Poly d (fun x => a*f x) := by
  simpa only [Nat.zero_add] using Poly.mul (.const a) h

theorem Poly.sub (hf : Poly d f) (hg : Poly d g) : Poly d (fun x => f x - g x) := by
  have eq : (fun x => f x - g x) = (fun x => f x + (-1)*g x) := by funext; grind only
  rw [eq]
  exact hf.add (hg.scale _)

theorem Poly.pow (hf : Poly d f) (n : Nat) : Poly (d*n) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [Nat.mul_zero,Semiring.pow_zero]; exact .const _
  | succ n ih =>
    simp only [Nat.mul_succ,Semiring.pow_succ]
    exact ih.mul hf

theorem Poly.affine {E : Nat} (hf : Poly d f) (u : Vec K E → Vec K D)
    (hu : ∀ i, Poly 1 (fun x => u x i)) : Poly d (fun x => f (u x)) := by
  induction hf with
  | const a => exact .const _
  | coord i => exact hu i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ le a => exact a.raise le

private def shift (h x : Vec K D) : Vec K D := fun i => x i + h i
private def diff (h : Vec K D) (f : Vec K D → K) (x : Vec K D) := f (shift h x) - f x

private theorem shifted (hf : Poly d f) (h : Vec K D) : Poly d (fun x => f (shift h x)) :=
  hf.affine _ (fun i => (Poly.coord i).add (.constant _))

private theorem dropDegree (hf : Poly d f) (h : Vec K D) :
    (d=0 → ∀ x, diff h f x=0) ∧ Poly (d-1) (diff h f) := by
  induction hf with
  | const a =>
    simp only [diff,AddCommGroup.sub_self]
    exact ⟨fun _ _ => trivial,.constant _⟩
  | coord i =>
    have eq : diff h (fun x => x i) = fun _ => h i := by
      funext x; unfold diff shift; grind only
    exact ⟨by omega,eq.symm ▸ Poly.const _⟩
  | @add n a b _ _ ia ib =>
    have eq : diff h (fun x => a x+b x) = fun x => diff h a x + diff h b x := by
      funext; unfold diff; grind only
    rw [eq]
    exact ⟨fun e x => by dsimp only; rw [ia.1 e,ib.1 e,AddCommMonoid.zero_add],ia.2.add ib.2⟩
  | @mul n m a b ha hb ia ib =>
    have eq : diff h (fun x => a x*b x) =
        fun x => diff h a x * b (shift h x) + a x * diff h b x := by
      funext; unfold diff; grind only
    rw [eq]
    constructor
    · intro z x
      dsimp only
      rw [ia.1 (by omega),ib.1 (by omega),Semiring.zero_mul,Semiring.mul_zero,AddCommMonoid.zero_add]
    apply Poly.add
    · by_cases z : n=0
      · simp only [ia.1 z,Semiring.zero_mul]; exact .constant _
      · exact (ia.2.mul (shifted hb h)).raise (by omega)
    · by_cases z : m=0
      · simp only [ib.1 z,Semiring.mul_zero]; exact .constant _
      · exact (ha.mul ib.2).raise (by omega)
  | raise _ le ih => exact ⟨fun e => ih.1 (by omega),ih.2.raise (by omega)⟩

private def cons (a : K) (x : Vec K D) : Vec K (D+1) := Fin.cases a x

def Grid (q : Nat) (x : Vec K D) : Prop := ∀ j, ∃ i : Nat, i≤q ∧ x j = (i:K)

private theorem lineDrop {k q : Nat} {F : Vec K (D+1) → K} (hf : Poly d F)
    (nz : F (cons 0 (fun _ => 0)) ≠ 0)
    (off : ∀ i : Nat, i≤k → ∀ x : Vec K D, Grid q x → (i≠0 ∨ x≠fun _ => 0) → F (cons (i:K) x)=0) :
    k≤d ∧ ∃ g : Vec K D → K, Poly (d-k) g ∧ g (fun _ => 0) ≠ 0 ∧
      ∀ x, Grid q x → x≠(fun _ => 0) → g x=0 := by
  induction k generalizing d F with
  | zero =>
    refine ⟨Nat.zero_le _,fun x => F (cons 0 x),hf.affine _ ?_,nz,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact .constant _
      | succ j => exact .coord j
    · intro x gx hx
      simpa only [Semiring.natCast_zero] using off 0 (by omega) x gx (Or.inr hx)
  | succ k ih =>
    let h : Vec K (D+1) := cons 1 (fun _ => 0)
    have move (a : K) (x : Vec K D) : shift h (cons a x) = cons (a+1) x := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact AddCommMonoid.add_zero _
    have dn : diff h F (cons 0 (fun _ => 0)) ≠ 0 := by
      have one := off 1 (by omega) (fun _ => 0)
        (fun _ => ⟨0,by omega,Semiring.natCast_zero.symm⟩) (Or.inl (by decide))
      simp only [Semiring.natCast_one] at one
      unfold diff
      rw [move,AddCommMonoid.zero_add,one]
      grind only
    have drop := dropDegree hf h
    have pos : d≠0 := fun z => dn (drop.1 z _)
    obtain ⟨le,g,hg,ng,og⟩ := ih drop.2 dn (by
      intro i hi x gx bad
      unfold diff
      rw [move,← Semiring.natCast_succ,off (i+1) (by omega) x gx (Or.inl (by omega)),
        off i (by omega) x gx bad,AddCommGroup.sub_self])
    rw [show d-(k+1)=d-1-k by omega]
    exact ⟨by omega,g,hg,ng,og⟩

theorem deltaDegree {p q : Nat} (row : ∀ i : Nat, i<p → (i:K)=0 → i=0)
    (hq : q<p) (hf : Poly d f) (nz : f (fun _ => 0) ≠ 0)
    (off : ∀ x, Grid q x → x≠(fun _ => 0) → f x=0) : D*q ≤ d := by
  induction D generalizing d with
  | zero => simp
  | succ D ih =>
    have eq : cons (D := D) (0:K) (fun _ => 0) = fun _ => 0 := by
      funext i; cases i using Fin.cases <;> rfl
    obtain ⟨le,g,hg,ng,og⟩ := lineDrop (q := q) (k := q) hf (by rw [eq]; exact nz) (by
      intro i hi x gx bad
      apply off
      · intro j
        cases j using Fin.cases with
        | zero => exact ⟨i,hi,rfl⟩
        | succ j => exact gx j
      intro e
      rcases bad with h|h
      · exact h (row i (by omega) (congrFun e 0))
      · exact h (funext fun j => congrFun e j.succ))
    have := ih hg ng og
    rw [Nat.succ_mul]
    omega

-- A polynomial observable can be any field-valued test on the colors
-- whose pullback along the coloring has small total degree.
variable {C : Type} {paint : Vec K D → C}

def Observable (paint : Vec K D → C) (d : Nat) (u : C → K) :=
  Poly d (fun x => u (paint x))

def Distinguishes (paint : Vec K D → C) (d : Nat) (a b : C) :=
  ∃ u, Observable paint d u ∧ u a ≠ u b

private noncomputable def misses (u : C → K) (es : List (C × C)) := by
  classical
  exact es.filter (fun e => decide (u e.1 = u e.2))

omit [Field K] in
private theorem memMiss {u : C → K} {es : List (C × C)} {e : C × C} :
    e ∈ misses u es ↔ e ∈ es ∧ u e.1 = u e.2 := by
  classical
  simp [misses]

private theorem avg (xs : List K) (hs : xs.Nodup) (u w : C → K)
    (es : List (C × C)) (sep : ∀ e ∈ es, u e.1 ≠ u e.2) :
    (xs.map (fun a => (misses (fun c => w c + a*u c) es).length)).sum ≤ es.length := by
  classical
  induction es with
  | nil =>
    clear hs
    induction xs <;> simp_all [misses]
  | cons e es ih =>
    let test (a : K) := decide (w e.1 + a*u e.1 = w e.2 + a*u e.2)
    have unique (a b : K) (ha : test a) (hb : test b) : a=b := by
      have h := sep e (by simp)
      simp only [test,decide_eq_true_eq] at ha hb
      have z : (a-b)*(u e.1-u e.2)=0 := by grind only
      rcases QuinticIterationEndToEnd.field_mul_eq_zero z with h'|h' <;> grind only
    have cnt : (xs.filter test).length ≤ 1 := by
      have nd := List.Pairwise.filter test hs
      have eq (a b : K) (ha : a ∈ xs.filter test) (hb : b ∈ xs.filter test) :=
        unique a b (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
      generalize xs.filter test = ys at nd eq ⊢
      match ys with
      | [] => simp
      | [_] => simp
      | a::b::ys =>
        exact False.elim ((List.nodup_cons.mp nd).1 (by rw [eq a b (by simp) (by simp)]; simp))
    have recBound := ih (fun x hx => sep x (by simp [hx]))
    have add (ys : List K) :
        (ys.map (fun a => (misses (fun c => w c + a*u c) (e::es)).length)).sum =
        (ys.map (fun a => (misses (fun c => w c + a*u c) es).length)).sum +
        (ys.filter test).length := by
      induction ys with
      | nil => simp
      | cons a ys step =>
        simp only [List.map_cons,List.sum_cons,step,List.filter_cons]
        simp only [misses,List.filter_cons,test]
        split <;> (try simp only [List.length_cons]) <;> omega
    rw [add,List.length_cons]
    omega

omit [Field K] in
private theorem chooseAvg (xs : List K) (pos : 0<xs.length) (f : K → Nat) :
    ∃ a, xs.length*f a ≤ (xs.map f).sum := by
  suffices ∀ ys : List K, 0<ys.length → ∃ a, ∀ b ∈ ys, f a ≤ f b by
    obtain ⟨a,ha⟩ := this xs pos
    refine ⟨a,?_⟩
    clear pos
    induction xs with
    | nil => simp
    | cons b xs ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add (ha b (by simp)) (ih (fun c hc => ha c (by simp [hc])))
  intro ys
  induction ys with
  | nil => simp
  | cons b ys ih =>
    intro _
    cases ys with
    | nil => exact ⟨b,by simp⟩
    | cons c ys =>
      obtain ⟨a,h⟩ := ih (by simp)
      by_cases le : f a≤f b
      · exact ⟨a,fun z hz => by rcases List.mem_cons.mp hz with rfl|t; exact le; exact h z t⟩
      · exact ⟨b,fun z hz => by
          rcases List.mem_cons.mp hz with rfl|t
          · omega
          · exact Nat.le_trans (by omega) (h z t)⟩

private theorem partitionLen {A : Type} (es : List A) (t : A → Bool) :
    es.length = (es.filter t).length + (es.filter fun e => !t e).length := by
  induction es with
  | nil => rfl
  | cons e es ih => cases h : t e <;> simp [h] <;> omega

private theorem compress (xs : List K) (hs : xs.Nodup) (pos : 0<xs.length)
    (es : List (C × C)) (sep : ∀ e ∈ es, Distinguishes paint d e.1 e.2) :
    ∃ w, Observable paint d w ∧ xs.length*(misses w es).length ≤ es.length := by
  classical
  generalize eq : es.length = n
  induction n using Nat.strongRecOn generalizing es with
  | ind n ih =>
    subst n
    cases es with
    | nil => exact ⟨fun _ => 0,Poly.constant _,by simp [misses]⟩
    | cons e es =>
      obtain ⟨u,hu,ne⟩ := sep e (by simp)
      let t (b : C × C) := decide (u b.1 = u b.2)
      let rest := (e::es).filter t
      let good := (e::es).filter (fun b => !t b)
      have len : (e::es).length = rest.length + good.length := partitionLen _ t
      have gp : 0<good.length := by simp [good,t,ne]
      obtain ⟨w,hw,le⟩ := ih rest.length (by omega) rest
        (fun b hb => sep b (List.mem_filter.mp hb).1) rfl
      let v (a : K) (c : C) := w c + a*u c
      obtain ⟨a,ha⟩ := chooseAvg xs pos (fun a => (misses (v a) good).length)
      have cost : xs.length*(misses (v a) good).length ≤ good.length :=
        Nat.le_trans ha (avg xs hs u w good (by
          intro b hb
          have h := (List.mem_filter.mp hb).2
          simpa [t] using h))
      refine ⟨v a,Poly.add hw (Poly.scale hu a),?_⟩
      have splitCount (bs : List (C × C)) :
          (misses (v a) bs).length = (misses w (bs.filter t)).length +
          (misses (v a) (bs.filter fun b => !t b)).length := by
        induction bs with
        | nil => rfl
        | cons b bs step =>
          by_cases z : u b.1 = u b.2
          · have iff : v a b.1 = v a b.2 ↔ w b.1 = w b.2 := by unfold v; grind only
            by_cases same : w b.1 = w b.2 <;> simp [misses,t,z,iff,same] at step ⊢ <;> omega
          · by_cases same : v a b.1 = v a b.2 <;> simp [misses,t,z,same] at step ⊢ <;> omega
      rw [splitCount,Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add le cost) (Nat.le_of_eq len.symm)

private theorem tests (xs : List K) (hs : xs.Nodup) (pos : 0<xs.length)
    (es : List (C × C)) (sep : ∀ e ∈ es, Distinguishes paint d e.1 e.2)
    {k : Nat} (size : es.length < xs.length^k) :
    ∃ us : List (C → K), us.length=k ∧ (∀ u ∈ us, Observable paint d u) ∧
      ∀ e ∈ es, ∃ u ∈ us, u e.1 ≠ u e.2 := by
  induction k generalizing es with
  | zero =>
    have h : es=[] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at size; omega)
    exact ⟨[],by simp [h]⟩
  | succ k ih =>
    obtain ⟨w,hw,le⟩ := compress xs hs pos es sep
    rw [Nat.pow_succ'] at size
    have small := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt le size)
    obtain ⟨us,len,obs,dist⟩ := ih (misses w es) (fun e he => sep e (memMiss.mp he).1) small
    refine ⟨w::us,by simp [len],?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact hw
      · exact obs u h
    · intro e he
      by_cases eq : w e.1 = w e.2
      · obtain ⟨u,hu,ne⟩ := dist e (memMiss.mpr ⟨he,eq⟩)
        exact ⟨u,by simp [hu],ne⟩
      · exact ⟨w,by simp,eq⟩

def dilate (a : K) (x : Vec K D) : Vec K D := fun i => a*x i

private theorem checks {p : Nat} (hp : 1<p) (fermat : ∀ a : K, a≠0 → a^(p-1)=1)
    (a : K) (us : List (C → K)) (obs : ∀ u ∈ us, Observable paint d u) :
    ∃ F : Vec K D → K, Poly (us.length*(d*(p-1))) F ∧ F (fun _ => 0)=1 ∧
      ∀ x, (∃ u ∈ us, u (paint (dilate (-a) x)) ≠ u (paint (dilate a x))) → F x=0 := by
  induction us with
  | nil => exact ⟨fun _ => 1,Poly.constant _,rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨F,hF,one,off⟩ := ih (fun v h => obs v (by simp [h]))
    have h : Poly d (fun x => u (paint x)) := obs u (by simp)
    have line (b : K) := h.affine (dilate b) (fun i => (Poly.coord i).scale b)
    let g x := u (paint (dilate (-a) x)) - u (paint (dilate a x))
    have hg : Poly d g := (line (-a)).sub (line a)
    refine ⟨fun x => F x * (1-g x^(p-1)),?_,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      exact hF.mul ((Poly.constant 1).sub (hg.pow _))
    · have zero : g (fun _ => 0)=0 := by
        have z (b : K) : dilate b (fun _ : Fin D => 0) = fun _ => 0 := funext fun _ => Semiring.mul_zero _
        simp only [g,z,AddCommGroup.sub_self]
      dsimp only
      rw [one,zero,show p-1=(p-2)+1 by omega,Semiring.pow_succ,Semiring.mul_zero]
      grind only
    · rintro x ⟨v,hv,ne⟩
      dsimp only
      rcases List.mem_cons.mp hv with rfl|h'
      · have nz : g x≠0 := by unfold g; grind only
        rw [fermat _ nz,AddCommGroup.sub_self,Semiring.mul_zero]
      · rw [off x ⟨v,h',ne⟩,Semiring.zero_mul]

/-- At the origin alone, two mirror equalities cost at most 2d per test. -/
theorem dimension {p q : Nat} (hq : q<p) (hp : 1<p) (row : ∀ i : Nat, i<p → (i:K)=0 → i=0)
    (fermat : ∀ a : K, a≠0 → a^(p-1)=1)
    (us : List (C → K)) (obs : ∀ u ∈ us, Observable paint d u)
    (sep : ∀ x : Vec K D, Grid q x → x≠(fun _ => 0) →
      ∃ a ∈ ([1,3] : List K), ∃ u ∈ us, u (paint (dilate (-a) x)) ≠ u (paint (dilate a x))) :
    D*q ≤ 2*d*us.length*(p-1) := by
  obtain ⟨F,hF,f1,f0⟩ := checks hp fermat 1 us obs
  obtain ⟨G,hG,g1,g0⟩ := checks hp fermat 3 us obs
  have h := deltaDegree row hq (hF.mul hG) (by
    rw [f1,g1,Semiring.one_mul]; exact Ne.symm Field.zero_ne_one) (by
      intro x gx hx
      obtain ⟨a,ha,t⟩ := sep x gx hx
      simp at ha
      rcases ha with rfl|rfl
      · rw [f0 x t,Semiring.zero_mul]
      · rw [g0 x t,Semiring.mul_zero])
  have eq : us.length*(d*(p-1)) + us.length*(d*(p-1)) = 2*d*us.length*(p-1) := by
    rw [← Nat.two_mul]; ac_rfl
  rw [eq] at h
  exact h

/-- Only the four dilates of points of the grid need to use the given palette. -/
theorem grid_palette {p k q : Nat} (hq : q<p) (hp : 1<p) (row : ∀ i : Nat, i<p → (i:K)=0 → i=0)
    (fermat : ∀ a : K, a≠0 → a^(p-1)=1) (xs : List K) (hs : xs.Nodup) (len : xs.length=p)
    (colors : List C) (cover : ∀ x, Grid q x → ∀ a ∈ ([1,3] : List K),
      paint (dilate (-a) x) ∈ colors ∧ paint (dilate a x) ∈ colors)
    (dist : ∀ a b, a≠b → Distinguishes paint d a b)
    (sep : ∀ x : Vec K D, Grid q x → x≠(fun _ => 0) →
      ∃ a ∈ ([1,3] : List K), paint (dilate (-a) x) ≠ paint (dilate a x))
    (large : 2*d*k*(p-1) < D*q) : p^k ≤ colors.length^2 := by
  classical
  apply Nat.le_of_not_gt
  intro bad
  let pairs := colors.flatMap (fun a => colors.map (fun b => (a,b)))
  let es := pairs.filter (fun e => decide (e.1≠e.2))
  have count (cs : List C) :
      (cs.flatMap (fun a => colors.map (fun b => (a,b)))).length = cs.length*colors.length := by
    induction cs with
    | nil => simp
    | cons a cs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  have bound : es.length<xs.length^k := by
    rw [len]
    apply Nat.lt_of_le_of_lt (List.length_filter_le _ pairs) _
    unfold pairs
    rw [count,← Nat.pow_two]
    exact bad
  obtain ⟨us,l,obs,h⟩ := tests (paint := paint) (d := d) xs hs (by omega) es
    (fun e he => dist _ _ (of_decide_eq_true (List.mem_filter.mp he).2)) bound
  have le := dimension hq hp row fermat us obs (by
    intro x gx hx
    obtain ⟨a,ha,ne⟩ := sep x gx hx
    obtain ⟨left,right⟩ := cover x gx a ha
    refine ⟨a,ha,h (paint (dilate (-a) x),paint (dilate a x)) ?_⟩
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,left,List.mem_map.mpr ⟨_,right,rfl⟩⟩,
      decide_eq_true ne⟩)
  rw [l] at le
  omega

open QuinticIterationEndToEnd in
/-- For every k with 2dk < D the actual image has at least p^(k/2) elements.
    Only mirror separation at the origin is needed in the proof. -/
theorem palette_lower_bound {p R k : Nat} [NeZero p] (prime : IsPrime p)
    (F : Vec (Fin p) D → Vec (Fin p) R)
    (poly : letI := PrimeResidues.field prime
            ∀ i, Poly d (fun x => F x i))
    (sep : SeparatesVec D R (Fin p) F)
    (colors : List (Vec (Fin p) R)) (cover : ∀ x, F x ∈ colors)
    (large : 2*d*k < D) : p^k ≤ colors.length^2 := by
  letI := PrimeResidues.field prime
  have hp := prime.1
  apply grid_palette (q := p-1) (by omega) prime.1 _ (FinFieldInstances.prime_fermat prime)
    (List.finRange p) _ _ colors (fun _ _ _ _ => ⟨cover _,cover _⟩) _ _
    (Nat.mul_lt_mul_of_pos_right large (by omega))
  · intro i hi h
    exact (Nat.mod_eq_of_lt hi).symm.trans ((congrArg Fin.val h).trans (Nat.zero_mod _))
  · exact List.nodup_finRange p
  · simp
  · intro a b ne
    have ex : ∃ i, a i ≠ b i := by
      apply Classical.byContradiction
      intro no
      exact ne (funext fun i => Classical.byContradiction fun h => no ⟨i,h⟩)
    obtain ⟨i,hi⟩ := ex
    exact ⟨fun z => z i,poly i,hi⟩
  · intro x _ hx
    apply Classical.byContradiction
    intro bad
    have eq (a : Fin p) (ha : a ∈ ([1,3] : List (Fin p))) :
        F (dilate (-a) x) = F (dilate a x) :=
      Classical.byContradiction fun ne => bad ⟨a,ha,ne⟩
    apply hx
    apply sep (fun _ => 0)
    constructor
    · simp only [AddCommMonoid.zero_add]; exact eq 3 (by simp)
    · simp only [AddCommMonoid.zero_add]; exact eq 1 (by simp)

#print axioms dimension
#print axioms grid_palette
#print axioms palette_lower_bound
end PathWeaverFormal.PolynomialPaletteBarrier

