import PathWeaverFormal.Volume.Rank

/-!
Two times are sampled after taking powers on the whole interval.
For the integer certificate only principal minors at time four and
one side of the mixed minor inequalities at time two are needed.
-/
namespace PathWeaverFormal.Volume
open PairConflict Jsp158
variable {N L m i j k l : Nat} {A B C : Mat} {w : Nat → Nat}

def sq (N : Nat) (A : Mat) (i j : Nat) :=
  ((List.range N).map (fun k => A i k * A j k)).sum

theorem sym (N : Nat) (A : Mat) (i j : Nat) : sq N A i j = sq N A j i := by
  unfold sq
  simp only [Nat.mul_comm (A i _) (A j _)]

theorem via (A : Mat) (i j : Nat) (hk : k<N) :
    A i k * A j k ≤ sq N A i j := by
  unfold sq
  have h := List.perm_cons_erase (List.mem_range.mpr hk)
  rw [(h.map (fun z => A i z * A j z)).sum_nat,List.map_cons,List.sum_cons]
  omega

/-- All orders of a sampled set. The index m is unchanged by permutations. -/
inductive Window (N : Nat) (w : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Prop
  | ap (a d : Nat) (pos : 0<d) (last : a+3*d<N) :
      Window N w (min (min (w a) (w (a+d))) (min (w (a+2*d)) (w (a+3*d))))
        a (a+d) (a+2*d) (a+3*d)
  | ab {m i j k l : Nat} : Window N w m i j k l → Window N w m j i k l
  | bc {m i j k l : Nat} : Window N w m i j k l → Window N w m i k j l
  | cd {m i j k l : Nat} : Window N w m i j k l → Window N w m i j l k

theorem Window.bounds (q : Window N w m i j k l) :
    i<N ∧ j<N ∧ k<N ∧ l<N ∧ m≤w i ∧ m≤w j ∧ m≤w k ∧ m≤w l := by
  induction q <;> omega

theorem Window.colors {c : Nat → Nat} (q : Window N w m i j k l) (ok : Legal N c) :
    AtLeastThreeColors (c i) (c j) (c k) (c l) := by
  induction q with
  | ap a d pos last => exact ok a d pos last
  | _ => unfold AtLeastThreeColors at *; grind only

def cut (n : Nat) := n*n
def edge (n : Nat) := 2*cut n
def unit (n : Nat) := cut n*cut n

structure Tests (N : Nat) (w : Nat → Nat) (B C : Mat) : Prop where
  principal : ∀ {m i j k l}, Window N w m i j k l →
    2*(C i j*C i k*C j k) ≤ (unit m * unit m)^3
  mixed : ∀ {m i j k l}, Window N w m i j k l →
    B i j*B i j*B k l ≤ B i j*(B i k*B j l+B i l*B j k) + (unit m)^3

structure Data (N L : Nat) (w : Nat → Nat) (A : Mat) : Prop where
  pos : 0<L
  diag : ∀ i, i<N → A i i=cut L
  symmetric : ∀ i j, i<N → j<N → A i j=A j i
  cap : ∀ i j, i<N → j<N → A i j≤cut L
  bounded : ∀ i, i<N → w i≤L
  mass : ((List.range N).map w).sum≤4*L
  tests : Tests N w (sq N A) (sq N (sq N A))

private theorem zero_off {c : Nat → Nat}
    (supp : ∀ i j, c i≠c j → A i j=0) (ne : c i≠c j) :
    sq N A i j=0 := by
  unfold sq
  induction List.range N with
  | nil => simp
  | cons k xs ih =>
    by_cases e : c i=c k
    · simp [supp j k (fun h => ne (e.trans h.symm)),ih]
    · simp [supp i k e,ih]

def block (c : Nat → Nat) (i j : Nat) := if c i=c j then 1 else 0

theorem of_legal {c : Nat → Nat} (ok : Legal N c) :
    Data N 1 (fun _ => 0) (block c) := by
  have off : ∀ i j, c i≠c j → block c i j=0 := fun i j h => by simp [block,h]
  have b : ∀ i j, c i≠c j → sq N (block c) i j=0 := fun _ _ => zero_off off
  have d : ∀ i j, c i≠c j → sq N (sq N (block c)) i j=0 := fun _ _ => zero_off b
  refine ⟨by decide,fun i _ => by simp [block,cut],?_,?_,by simp,?_,⟨?_,?_⟩⟩
  · intro i j _ _
    simp [block,eq_comm]
  · intro i j _ _
    unfold block cut
    split <;> decide
  · induction List.range N <;> simp_all
  · intro m i j k l q
    have h := q.colors ok
    have alt : c i≠c j ∨ c i≠c k ∨ c j≠c k := by unfold AtLeastThreeColors at h;grind only
    rcases alt with e|e|e
    · simp [d i j e]
    · simp [d i k e]
    · simp [d j k e]
  · intro m i j k l q
    have h := q.colors ok
    have alt : c i≠c j ∨ c k≠c l := by unfold AtLeastThreeColors at h;grind only
    rcases alt with e|e
    · simp [b i j e]
    · simp [b k l e]

private theorem prod_gt {u x y : Nat} (h : u<x) (g : u<y) : u*u<x*y :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right u (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_left g (by omega : 0<x))

private theorem triangle {t x y z : Nat} (h : t<x) (g : t<y) (f : t<z) :
    t^3 < 2*(x*y*z) := by
  rw [show t^3=t*t*t by simp [Nat.pow_succ]]
  have h1 := prod_gt h g
  have h2 := Nat.mul_lt_mul_of_pos_left f (by omega : 0<x*y)
  have h3 := Nat.mul_le_mul_right t (Nat.le_of_lt h1)
  omega

/-- A large two-edge star creates a positive principal minor at the next time. -/
theorem no_star (d : Data N L w A) (q : Window N w m i j k l)
    (x : unit m < sq N A i j) (y : unit m < sq N A i k) : False := by
  have b := q.bounds
  have ml : m≤L := Nat.le_trans b.2.2.2.2.1 (d.bounded i b.1)
  have diag : unit m ≤ sq N A i i := by
    have v := via A i i b.1
    rw [d.diag i b.1] at v
    have u : cut m ≤ cut L := Nat.mul_le_mul ml ml
    exact Nat.le_trans (Nat.mul_le_mul u u) v
  have star (j) (h : unit m < sq N A i j) :
      unit m*unit m < sq N (sq N A) i j := by
    have v := via (sq N A) i j b.1
    rw [sym N A j i] at v
    have pos := via A i i b.1
    rw [d.diag i b.1] at pos
    have pc : 0<cut L := Nat.mul_pos d.pos d.pos
    have pd := Nat.lt_of_lt_of_le (Nat.mul_pos pc pc) pos
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ diag)
      (Nat.mul_lt_mul_of_pos_left h pd)) v
  have v := via (sq N A) j k b.1
  rw [sym N A j i,sym N A k i] at v
  exact Nat.not_lt_of_le (d.tests.principal q)
    (triangle (star j x) (star k y) (Nat.lt_of_lt_of_le (prod_gt x y) v))

private theorem mixed_fail {t x y u v s z : Nat} (hx : 4*t<x) (hy : 4*t<y)
    (hu : u≤t) (hv : v≤t) (hs : s≤t) (hz : z≤t)
    (h : x*x*y ≤ x*(u*v+s*z)+t^3) : False := by
  have a := Nat.mul_le_mul_left x
    (Nat.add_le_add (Nat.mul_le_mul hu hv) (Nat.mul_le_mul hs hz))
  have b := Nat.mul_le_mul_left x (Nat.le_of_lt (prod_gt hx hy))
  rw [show 4*t*(4*t)=16*(t*t) by
        rw [show 16=4*4 by decide];ac_rfl,
      show x*(16*(t*t))=16*(x*(t*t)) by ac_rfl,← Nat.mul_assoc x x y] at b
  rw [Nat.mul_add x (t*t) (t*t)] at a
  have c := Nat.mul_le_mul_right (t*t) (show t≤x by omega)
  rw [show t^3=t*(t*t) by simp [Nat.pow_succ,Nat.mul_assoc]] at h
  have pos : 0<x*x*y := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  omega

theorem no_matching (d : Data N L w A) (q : Window N w m i j k l)
    (x : 4*unit m < sq N A i j) (y : 4*unit m < sq N A k l) : False := by
  have a : unit m < sq N A i j := by omega
  have b : unit m < sq N A j i := by rw [sym N A j i];exact a
  exact mixed_fail x y
    (Nat.le_of_not_gt (no_star d q a))
    (Nat.le_of_not_gt (no_star d q.ab.cd b))
    (Nat.le_of_not_gt (no_star d q.cd a))
    (Nat.le_of_not_gt (no_star d q.ab b))
    (d.tests.mixed q)

end PathWeaverFormal.Volume
