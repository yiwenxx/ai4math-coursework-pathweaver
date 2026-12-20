import Init

/-!
Rational Cauchy sequences for exact finite Fourier analysis. Only the
ordered field and the two bounded polynomial root constructions are needed.
-/
namespace PathWeaverFormal.Roth

def Eventually (P : Nat → Prop) := ∃ n, ∀ i, n≤i → P i

theorem Eventually.map {P Q : Nat → Prop} (h : Eventually P)
    (f : ∀ i, P i → Q i) : Eventually Q := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun i hi => f _ (h i hi)⟩

theorem Eventually.both {P Q : Nat → Prop} (h : Eventually P)
    (l : Eventually Q) : Eventually (fun i => P i ∧ Q i) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,l⟩ := l
  exact ⟨n+m,fun i hi => ⟨h i (by omega),l i (by omega)⟩⟩

theorem Eventually.some {P : Nat → Prop} (h : Eventually P) : ∃ i, P i := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,h _ (Nat.le_refl _)⟩

def Close (r a b : Rat) := a ≤ b+r ∧ b ≤ a+r

theorem Close.sym {r a b : Rat} (h : Close r a b) : Close r b a := And.symm h

theorem Close.add {r a b c d : Rat} (h : Close (r/2) a b)
    (l : Close (r/2) c d) : Close r (a+c) (b+d) := by
  unfold Close at *
  grind only

theorem Close.chain {r a b c : Rat} (h : Close (r/2) a b)
    (l : Close (r/2) b c) : Close r a c := by
  unfold Close at *
  grind only

theorem Close.scale {r a b c d : Rat} (h : Close r a b)
    (hc : Close d c 0) : Close (r*d) (a*c) (b*c) := by
  unfold Close at *
  have pos : 0≤r := by grind only
  have upper := Rat.mul_le_mul_of_nonneg_left (by grind only : c≤d) pos
  have lower := Rat.mul_le_mul_of_nonneg_left (by grind only : -c≤d) pos
  rcases @Rat.le_total 0 c with p|p
  · have := Rat.mul_le_mul_of_nonneg_right h.1 p
    have := Rat.mul_le_mul_of_nonneg_right h.2 p
    grind only
  · have := Rat.mul_le_mul_of_nonneg_right h.1 (by grind only : 0≤ -c)
    have := Rat.mul_le_mul_of_nonneg_right h.2 (by grind only : 0≤ -c)
    grind only

theorem Close.prod {r a b c d k : Rat} (pk : 0<k)
    (h : Close (r/(2*k)) a b) (l : Close (r/(2*k)) c d)
    (hb : Close k b 0) (hc : Close k c 0) : Close r (a*c) (b*d) := by
  have e : r/(2*k)*k=r/2 := by
    have : k≠0 := by grind only
    grind only
  have u := h.scale hc
  have w := l.scale hb
  rw [e] at u
  rw [e,Rat.mul_comm c,Rat.mul_comm d] at w
  exact u.chain w

structure Seq where
  val : Nat → Rat
  small : ∀ r : Rat, 0<r → ∃ n, ∀ i, n≤i → ∀ j, n≤j → Close r (val i) (val j)

namespace Seq
variable {x y z x' y' : Seq}

def const (a : Rat) : Seq :=
  ⟨fun _ => a,fun _ h => ⟨0,fun _ _ _ _ => by unfold Close;grind only⟩⟩

def neg (x : Seq) : Seq := ⟨fun i => -x.val i,by
  intro r hr
  obtain ⟨n,s⟩ := x.small r hr
  refine ⟨n,fun i hi j hj => ?_⟩
  have := s i hi j hj
  unfold Close at *
  grind only⟩

def add (x y : Seq) : Seq := ⟨fun i => x.val i+y.val i,by
  intro r hr
  obtain ⟨n,s⟩ := x.small (r/2) (by grind only)
  obtain ⟨m,t⟩ := y.small (r/2) (by grind only)
  exact ⟨n+m,fun i hi j hj =>
    (s i (by omega) j (by omega)).add (t i (by omega) j (by omega))⟩⟩

theorem bounded (x : Seq) : ∃ k : Rat, 0<k ∧ Eventually (fun i => Close k (x.val i) 0) := by
  obtain ⟨n,h⟩ := x.small 1 (by decide)
  rcases @Rat.le_total (x.val n) 0 with p|p
  · refine ⟨1-x.val n,by grind only,n,fun i hi => ?_⟩
    have := h i hi n (by omega)
    unfold Close at *
    grind only
  · refine ⟨1+x.val n,by grind only,n,fun i hi => ?_⟩
    have := h i hi n (by omega)
    unfold Close at *
    grind only

theorem joint (x y : Seq) : ∃ k : Rat, 0<k ∧
    Eventually (fun i => Close k (x.val i) 0 ∧ Close k (y.val i) 0) := by
  obtain ⟨k,p,a⟩ := x.bounded
  obtain ⟨l,q,b⟩ := y.bounded
  refine ⟨k+l,by grind only,(a.both b).map (fun i h => ?_)⟩
  unfold Close at *
  grind only

theorem div_pos {r k : Rat} (hr : 0<r) (pk : 0<k) : 0<r/k :=
  (Rat.lt_div_iff pk).mpr (by simpa using hr)

def mul (x y : Seq) : Seq := ⟨fun i => x.val i*y.val i,by
  intro r hr
  obtain ⟨k,p,N,h⟩ := joint x y
  have d := div_pos hr (by grind only : 0<2*k)
  obtain ⟨n,s⟩ := x.small _ d
  obtain ⟨m,t⟩ := y.small _ d
  refine ⟨n+m+N,fun i hi j hj => ?_⟩
  exact Close.prod p (s i (by omega) j (by omega)) (t i (by omega) j (by omega))
    (h j (by omega)).1 (h i (by omega)).2⟩

def Equiv (x y : Seq) :=
  ∀ r, 0<r → Eventually (fun i => Close r (x.val i) (y.val i))

theorem coincide (h : Eventually (fun i => x.val i=y.val i)) : Equiv x y := by
  intro r hr
  exact h.map (fun _ e => by unfold Close;grind only)

theorem same (h : ∀ i, x.val i=y.val i) : Equiv x y :=
  coincide ⟨0,fun i _ => h i⟩

theorem Equiv.refl (x : Seq) : Equiv x x := same (fun _ => rfl)
theorem Equiv.symm (h : Equiv x y) : Equiv y x :=
  fun _ p => (h _ p).map (fun _ t => t.sym)
theorem Equiv.trans (h : Equiv x y) (l : Equiv y z) : Equiv x z :=
  fun r p => ((h (r/2) (by grind only)).both (l (r/2) (by grind only))).map
    (fun _ t => t.1.chain t.2)

instance : Setoid Seq := ⟨Equiv,Equiv.refl,@Equiv.symm,@Equiv.trans⟩

theorem Equiv.neg (h : Equiv x y) : Equiv x.neg y.neg := by
  intro r p
  apply (h _ p).map
  intro i t
  unfold Seq.neg Close at *
  grind only

theorem Equiv.add (h : Equiv x y) (l : Equiv x' y') : Equiv (x.add x') (y.add y') :=
  fun r p => ((h (r/2) (by grind only)).both (l (r/2) (by grind only))).map
    (fun _ t => t.1.add t.2)

theorem Equiv.mul (h : Equiv x y) (l : Equiv x' y') : Equiv (x.mul x') (y.mul y') := by
  intro r hr
  obtain ⟨k,p,b⟩ := joint y x'
  have d := div_pos hr (by grind only : 0<2*k)
  exact ((b.both (h _ d)).both (l _ d)).map fun _ t =>
    Close.prod p t.1.2 t.2 t.1.1.1 t.1.1.2

def Gap (x y : Seq) := ∃ r : Rat, 0<r ∧ Eventually (fun i => x.val i+r≤y.val i)

theorem Gap.asymm (h : Gap x y) (l : Gap y x) : False := by
  obtain ⟨r,p,a⟩ := h
  obtain ⟨t,q,b⟩ := l
  obtain ⟨_,_,_⟩ := (a.both b).some
  grind only

theorem Gap.trans (h : Gap x y) (l : Gap y z) : Gap x z := by
  obtain ⟨r,p,a⟩ := h
  obtain ⟨t,q,b⟩ := l
  exact ⟨r,p,(a.both b).map (fun _ e => by grind only)⟩

theorem Gap.congr (h : Gap x y) (a : Equiv x x') (b : Equiv y y') : Gap x' y' := by
  obtain ⟨r,p,g⟩ := h
  refine ⟨r/2,by grind only,((g.both (a (r/4) (by grind only))).both
    (b (r/4) (by grind only))).map ?_⟩
  intro i e
  unfold Close at e
  grind only

theorem Equiv.not_gap (h : Equiv x y) : ¬ Gap x y :=
  fun g => (g.congr h (Equiv.refl _)).asymm (g.congr h (Equiv.refl _))

theorem approx (h : ¬ Gap y x) {r : Rat} (hr : 0<r) :
    Eventually (fun i => x.val i ≤ y.val i+r) := by
  obtain ⟨n,s⟩ := x.small (r/4) (by grind only)
  obtain ⟨m,t⟩ := y.small (r/4) (by grind only)
  refine ⟨n+m,fun i hi => ?_⟩
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨r/2,by grind only,n+m,fun j hj => ?_⟩
  have a := (s i (by omega) j (by omega)).1
  have b := (t i (by omega) j (by omega)).2
  grind only

theorem equiv_of_no_gap (h : ¬ Gap x y) (l : ¬ Gap y x) : Equiv x y :=
  fun _ p => (approx l p).both (approx h p)

theorem Gap.add (z : Seq) : Gap (x.add z) (y.add z) ↔ Gap x y := by
  unfold Gap Seq.add Eventually
  simp only
  constructor <;> rintro ⟨r,p,n,h⟩ <;> refine ⟨r,p,n,fun i hi => ?_⟩ <;>
    have := h i hi <;> grind only

theorem Gap.mul (h : Gap x y) (pos : Gap (const 0) z) : Gap (x.mul z) (y.mul z) := by
  obtain ⟨r,p,a⟩ := h
  obtain ⟨s,q,b⟩ := pos
  refine ⟨r*s,Rat.mul_pos p q,(a.both b).map ?_⟩
  intro i e
  have lo : s≤z.val i := by simpa [const,Rat.zero_add] using e.2
  have := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt p)
  have := Rat.mul_le_mul_of_nonneg_right e.1 (by grind only : 0≤z.val i)
  unfold Seq.mul
  grind only

theorem gap_const {a b : Rat} : Gap (const a) (const b) ↔ a<b := by
  constructor
  · rintro ⟨r,p,t⟩
    obtain ⟨i,h⟩ := t.some
    change a+r≤b at h
    grind only
  · intro h
    exact ⟨b-a,by grind only,0,fun i _ => by change a+(b-a)≤b;grind only⟩

theorem reciprocal {x : Seq} (pos : Gap (const 0) x) :
    ∃ y, Equiv (x.mul y) (const 1) := by
  obtain ⟨d,p,n,h⟩ := pos
  have low (i) (hi : n≤i) : d≤x.val i := by simpa [const,Rat.zero_add] using h i hi
  have nz (i) (hi : n≤i) : x.val i≠0 := by have := low _ hi;grind only
  let y : Seq := ⟨fun i => (x.val i)⁻¹,by
    intro r hr
    obtain ⟨m,t⟩ := x.small _ (Rat.mul_pos hr (Rat.mul_pos p p))
    refine ⟨n+m,fun i hi j hj => ?_⟩
    have u := low i (by omega)
    have v := low j (by omega)
    have e := nz i (by omega)
    have f := nz j (by omega)
    have z := t i (by omega) j (by omega)
    have one := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt p)
    have two := Rat.mul_le_mul_of_nonneg_left v (by grind only : 0≤x.val i)
    have cap := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans one two) (Rat.le_of_lt hr)
    have large := Rat.mul_pos (by grind only : 0<x.val i) (by grind only : 0<x.val j)
    unfold Close at *
    have a : (x.val i)⁻¹*(x.val i*x.val j)=x.val j := by
      rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ e,Rat.one_mul]
    have b : (x.val j)⁻¹*(x.val i*x.val j)=x.val i := by
      rw [Rat.mul_comm (x.val i),← Rat.mul_assoc,Rat.inv_mul_cancel _ f,Rat.one_mul]
    constructor <;> apply Rat.le_of_mul_le_mul_right _ large <;>
      rw [Rat.add_mul,a,b] <;> grind only⟩
  exact ⟨y,coincide ⟨n,fun i hi => Rat.mul_inv_cancel _ (nz i hi)⟩⟩

theorem inverse (x : Seq) (h : ¬ Equiv x (const 0)) :
    ∃ y, Equiv (x.mul y) (const 1) := by
  by_cases p : Gap (const 0) x
  · exact reciprocal p
  · have g : Gap x (const 0) := Classical.byContradiction (fun n => h (equiv_of_no_gap n p))
    have pos : Gap (const 0) x.neg := by
      obtain ⟨r,t,u⟩ := g
      refine ⟨r,t,u.map (fun i e => ?_)⟩
      change x.val i+r≤0 at e
      change 0+r≤ -x.val i
      grind only
    obtain ⟨y,eq⟩ := reciprocal pos
    refine ⟨y.neg,Equiv.trans ?_ eq⟩
    exact same (fun i => by change x.val i * (-y.val i) = -x.val i*y.val i; grind only)

end Seq
end PathWeaverFormal.Roth
