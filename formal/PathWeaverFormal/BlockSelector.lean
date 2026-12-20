import PathWeaverFormal.DigitAsymptotic

/-!
Four-term specialization of the block selection argument from Cinna Davis's
solved-conjectures project (results/ruzsa-uniform-progressions/coloring.md).
GridSelection and SubpolynomialGrowth prove the selector exists.
Here the energy levels share one unary selector and the sparse coloring is
obtained by indexing the neighbors of each word.
-/
namespace PathWeaverFormal.BlockSelector
open DigitPalette MirrorDigitTransfer
variable {m n p r L N : Nat}

def Covered (S : Fin m → Prop) (r : Nat) :=
  ∃ ids : Fin r → Fin m, ∀ i, S i → ∃ j, ids j = i

/-- A property of the ordered grid alone, independent of progressions. -/
def Selects {J : Nat} (T : (Fin m → Fin J) → Fin L → Fin m) (r : Nat) :=
  ∀ A B : Fin m → Fin J, (∀ i, (A i).val ≤ (B i).val) →
    (∀ j, A (T A j) = B (T A j)) → (∀ j, A (T B j) = B (T B j)) →
    Covered (fun i => A i ≠ B i) r

def norm (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => norm f k + f k ^ 2

theorem normLt (f : Nat → Nat) (small : ∀ j, f j < p) (k : Nat) :
    norm f k < k*p^2+1 := by
  induction k with
  | zero => simp [norm]
  | succ k ih =>
    rw [norm,Nat.succ_mul]
    have := Nat.pow_le_pow_left (Nat.le_of_lt (small k)) 2
    omega

private theorem blockOrder (a b c d : Nat → Nat) (k : Nat)
    (line : ∀ i, i<k → a i+c i=2*b i ∧ b i+d i=2*c i) :
    norm b k + norm c k ≤ norm a k + norm d k ∧
    (norm b k + norm c k = norm a k + norm d k →
      ∀ i, i<k → a i=d i ∧ b i=c i) := by
  induction k with
  | zero => simp [norm]
  | succ k ih =>
    obtain ⟨le,eq⟩ := ih (fun i hi => line i (by omega))
    obtain ⟨l,h⟩ := line k (by omega)
    have e : (a k : Int)^2 + (d k : Int)^2 =
        (b k : Int)^2 + (c k : Int)^2 + 4*((b k : Int)-c k)^2 := by
      have u : (a k : Int)+c k=2*b k := by omega
      have v : (b k : Int)+d k=2*c k := by omega
      grind only
    have pos := Int.sq_nonneg ((b k : Int)-c k)
    simp only [← Int.natCast_pow,← Int.natCast_add] at e
    simp only [norm]
    constructor
    · omega
    · intro he i hi
      by_cases lt : i<k
      · exact eq (by omega) i lt
      have sq : ((b k : Int)-c k)*((b k : Int)-c k)=0 := by rw [← Lean.Grind.Semiring.pow_two]; omega
      have z := (Int.mul_eq_zero.mp sq).elim id id
      rw [show i=k by omega]
      omega

theorem digitLt (hp : 0<p) (i x : Nat) : digit p i x<p := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ hp
  | succ i ih => exact ih (x/p)

def row (p n x : Nat) (i : Fin m) (j : Nat) := digit p (i.val*n+j) x

private def energy (p n x : Nat) (i : Fin m) : Fin (n*p^2+1) := by
  by_cases hp : 0<p
  · exact ⟨norm (row p n x i) n,normLt _ (fun _ => digitLt hp _ _) _⟩
  · exact ⟨0,by omega⟩

def block (hp : 0<p) (n x : Nat) (i : Fin m) : Fin (p^n) :=
  word n (fun j => ⟨row p n x i j.val,digitLt hp _ _⟩)

theorem sameBlock (hp : 0<p) {x y : Nat} {i : Fin m} (h : block hp n x i = block hp n y i)
    {j : Nat} (hj : j<n) : row p n x i j = row p n y i j :=
  congrArg Fin.val (congrFun (word_inj n h) ⟨j,hj⟩)

private theorem missing {K : Nat} (f : Fin K → Fin (K+1)) :
    ∃ z, ∀ i, z ≠ f i := by
  apply Classical.byContradiction
  intro bad
  have sub : List.finRange (K+1) ⊆ (List.finRange K).map f := by
    intro z _
    apply List.mem_map.mpr
    apply Classical.byContradiction
    intro none
    exact bad ⟨z,fun i e => none ⟨i,by simp,e.symm⟩⟩
  have h := List.Nodup.length_le_of_subset (List.nodup_finRange _) sub
  simp at h
  omega

private theorem greedy {K : Nat} (E : Nat → Nat → Prop)
    (index : ∀ y, ∃ key : Nat → Fin K, ∀ x z, E x y → E z y → key x = key z → x=z)
    (N : Nat) : ∃ c : Nat → Fin (K+1), ∀ x y, x<y → y<N → E x y → c x ≠ c y := by
  classical
  induction N with
  | zero => exact ⟨fun _ => ⟨0,by omega⟩,by intros; omega⟩
  | succ y ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨key,hk⟩ := index y
    let P (i : Fin K) (x : Nat) := E x y ∧ key x=i
    let banned (i : Fin K) := if h : ∃ x, P i x then c (Classical.choose h) else ⟨0,by omega⟩
    obtain ⟨z,hz⟩ := missing banned
    refine ⟨fun x => if x=y then z else c x,?_⟩
    intro a b ab lt edge
    by_cases eq : b=y
    · subst b
      simp only [ite_eq_right (by omega : ¬a=y),ite_true]
      have ex : ∃ x, P (key a) x := ⟨a,edge,rfl⟩
      have h := hz (key a)
      unfold banned at h
      rw [dite_eq_left ex] at h
      have chosen := Classical.choose_spec ex
      rw [hk _ a chosen.1 edge chosen.2] at h
      exact Ne.symm h
    · simpa [eq,show a≠y by omega] using hc a b ab (by omega) edge

theorem extDigits (hp : 0<p) (D a b : Nat) (ha : a<p^D) (hb : b<p^D)
    (digits : ∀ j, j<D → digit p j a=digit p j b) : a=b := by
  revert a b
  induction D with
  | zero => simp
  | succ D ih =>
    intro a b ha hb digits
    rw [Nat.pow_succ] at ha hb
    have top := ih (a/p) (b/p) ((Nat.div_lt_iff_lt_mul hp).mpr ha)
      ((Nat.div_lt_iff_lt_mul hp).mpr hb) (fun j hj => digits (j+1) (by omega))
    have low : a%p=b%p := digits 0 (by omega)
    have e := Nat.mod_add_div a p
    rw [low,top] at e
    exact e.symm.trans (Nat.mod_add_div b p)

theorem extBlocks (hp : 0<p) {x y : Nat} (hx : x<p^(m*n)) (hy : y<p^(m*n))
    (eq : ∀ i : Fin m, block hp n x i = block hp n y i) : x=y := by
  have all (k : Nat) (hk : k<m*n) : digit p k x = digit p k y := by
    have hn : 0<n := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
    have h := sameBlock hp (eq ⟨k/n,(Nat.div_lt_iff_lt_mul hn).mpr hk⟩) (Nat.mod_lt k hn)
    have e : k/n*n+k%n=k := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    simpa [row,e] using h
  exact extDigits hp _ _ _ hx hy all

/-- A single code distinguishes any two words at Hamming distance at most r.
    Its definition does not depend on the map producing the words. -/
theorem sparseWords (hp : 0<p) (hm : 0<m) (r : Nat) :
    ∃ c : (Fin m → Fin p) → Fin ((m*p)^r+1), ∀ u v, c u=c v →
      Covered (fun i => u i ≠ v i) r → u=v := by
  classical
  let enc (u : Fin m → Fin p) := (word m u).val
  let dec (x : Nat) := if h : ∃ u, enc u=x then Classical.choose h else fun _ => (⟨0,hp⟩ : Fin p)
  have inv (u : Fin m → Fin p) : dec (enc u)=u := by
    have h : ∃ v, enc v=enc u := ⟨u,rfl⟩
    unfold dec
    rw [dite_eq_left h]
    exact word_inj m (Fin.ext (Classical.choose_spec h))
  let E (x y : Nat) := enc (dec x)=x ∧ Covered (fun i => dec x i ≠ dec y i) r
  suffices ∀ y, ∃ key : Nat → Fin ((m*p)^r), ∀ x z, E x y → E z y → key x=key z → x=z by
    obtain ⟨c,hc⟩ := greedy E this (p^m)
    refine ⟨fun u => c (enc u),fun u v eq close => ?_⟩
    rcases Nat.lt_trichotomy (enc u) (enc v) with lt|e|gt
    · exact False.elim (hc _ _ lt (word m v).isLt ⟨by rw [inv],by rw [inv,inv]; exact close⟩ eq)
    · exact word_inj m (Fin.ext e)
    · refine False.elim (hc _ _ gt (word m u).isLt ⟨by rw [inv],?_⟩ eq.symm)
      rw [inv,inv]
      obtain ⟨ids,hits⟩ := close
      exact ⟨ids,fun i h => hits i (Ne.symm h)⟩
  intro y
  let ids (x : Nat) := if h : E x y then Classical.choose h.2 else fun _ : Fin r => (⟨0,hm⟩ : Fin m)
  have hits (x : Nat) (h : E x y) (i : Fin m) (ne : dec x i ≠ dec y i) :
      ∃ j, ids x j=i := by
    unfold ids
    rw [dite_eq_left h]
    exact Classical.choose_spec h.2 i ne
  let code (x : Nat) (j : Fin r) := join (ids x j) (dec x (ids x j))
  refine ⟨fun x => word r (code x),?_⟩
  intro x z hx hz e
  have same (j : Fin r) := join_inj (h := ids x j) (h' := ids z j)
    (l := dec x (ids x j)) (l' := dec z (ids z j)) (congrFun (word_inj r e) j)
  refine hx.1.symm.trans ((congrArg enc ?_).trans hz.1)
  funext i
  by_cases h : dec x i = dec y i
  · by_cases h' : dec z i = dec y i
    · exact h.trans h'.symm
    obtain ⟨j,hj⟩ := hits z hz i h'
    have t := (same j).2
    rwa [(same j).1,hj] at t
  · obtain ⟨j,hj⟩ := hits x hx i h
    have t := (same j).2
    rwa [← (same j).1,hj] at t

private theorem sparse (hp : 0<p) (hm : 0<m) (size : N≤p^(m*n)) (r : Nat) :
    ∃ c : Nat → Fin ((m*p^n)^r+1), ∀ x y, x<y → y<N →
      Covered (fun i : Fin m => block hp n x i ≠ block hp n y i) r → c x ≠ c y := by
  obtain ⟨c,hc⟩ := sparseWords (Nat.pow_pos hp (n := n)) hm r
  refine ⟨fun x => c (block hp n x),fun x y lt last close eq => Nat.ne_of_lt lt ?_⟩
  exact extBlocks hp (by omega) (by omega) (congrFun (hc _ _ eq close))

def budget (p m n L r : Nat) :=
  8^(m*n) * (1+m*n*(p-1)^2) * ((n*p^2+1)^m * (p^n)^L * ((m*p^n)^r+1))

/-- The only combinatorial input is the ordered-grid selector. -/
theorem h_le (odd : p%2=1) (hm : 0<m) (size : N≤p^(m*n))
    {T : (Fin m → Fin (n*p^2+1)) → Fin L → Fin m} (sel : Selects T r) :
    Jsp158.h N ≤ budget p m n L r := by
  have hp : 0<p := by omega
  obtain ⟨g,hg⟩ := sparse hp hm size r
  let E (x : Nat) : Fin m → Fin (n*p^2+1) := energy p n x
  let save (x : Nat) (j : Fin L) := block hp n x (T (E x) j)
  let aux (x : Nat) := join (join (word m (E x)) (word L (save x))) (g x)
  have readPair {x y : Nat} (e : aux x=aux y) :
      E x=E y ∧ (∀ j, block hp n x (T (E x) j)=block hp n y (T (E x) j)) ∧ g x=g y := by
    unfold aux at e
    obtain ⟨w,z⟩ := join_inj e
    obtain ⟨u,v⟩ := join_inj w
    have eq := word_inj m u
    refine ⟨eq,?_,z⟩
    intro j
    have t := congrFun (word_inj L v) j
    unfold save at t
    rwa [← eq] at t
  suffices ∀ a s, 0<s → a+3*s<N →
      (∀ j, j<m*n → digit p j a + digit p j (a+2*s) = 2*digit p j (a+s) ∧
        digit p j (a+s)+digit p j (a+3*s)=2*digit p j (a+2*s)) →
      aux a=aux (a+3*s) → aux (a+s) ≠ aux (a+2*s) by
    obtain ⟨paint,h⟩ := of_affine_mirror_free odd size aux this
    exact Jsp158.h_le_of_validOn h
  intro a s pos last line o i
  obtain ⟨eo,so,_⟩ := readPair o
  obtain ⟨ei,si,gi⟩ := readPair i
  have val (x : Nat) (b : Fin m) : (E x b).val = norm (row p n x b) n := by
    simp [E,energy,hp]
  have order (b : Fin m) :
      (E (a+s) b).val ≤ (E a b).val ∧
      (E (a+s) b=E a b ↔ block hp n (a+s) b=block hp n (a+2*s) b) ∧
      (E (a+s) b=E a b ↔ block hp n a b=block hp n (a+3*s) b) := by
    have lin := fun (j : Nat) (hj : j<n) => line (b.val*n+j) (by
      have h := Nat.mul_le_mul_right n b.isLt
      rw [Nat.succ_mul] at h
      omega)
    obtain ⟨le,eq⟩ := blockOrder (row p n a b) (row p n (a+s) b)
      (row p n (a+2*s) b) (row p n (a+3*s) b) n lin
    have out := congrArg Fin.val (congrFun eo b)
    have inn := congrArg Fin.val (congrFun ei b)
    rw [val,val] at out inn
    have iffE : E (a+s) b=E a b ↔ norm (row p n (a+s) b) n = norm (row p n a b) n := by
      rw [← val,← val]; exact ⟨congrArg Fin.val,Fin.ext⟩
    have back (same : ∀ j, j<n → row p n a b j = row p n (a+3*s) b j ∨
        row p n (a+s) b j = row p n (a+2*s) b j) : E (a+s) b=E a b := by
      apply iffE.mpr
      have all (j : Nat) (hj : j<n) : row p n (a+s) b j = row p n a b j := by
        have h := lin j hj
        have t := same j hj
        unfold row at t ⊢
        omega
      suffices ∀ k, k≤n → norm (row p n (a+s) b) k=norm (row p n a b) k from this n (by omega)
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih => intro hk; rw [norm,norm,ih (by omega),all k (by omega)]
    have both (e : E (a+s) b=E a b) := eq (by have := iffE.mp e; omega)
    refine ⟨by rw [val,val]; omega,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro e
      unfold block
      exact congrArg (word n) (funext fun j => Fin.ext (both e _ j.isLt).2)
    · exact fun e => back (fun _ hj => Or.inr (sameBlock hp e hj))
    · intro e
      unfold block
      exact congrArg (word n) (funext fun j => Fin.ext (both e _ j.isLt).1)
    · exact fun e => back (fun _ hj => Or.inl (sameBlock hp e hj))
  obtain ⟨ids,cover⟩ := sel (E (a+s)) (E a) (fun b => (order b).1)
    (fun j => (order _).2.1.mpr (si j)) (fun j => (order _).2.2.mpr (so j))
  exact hg (a+s) (a+2*s) (by omega) (by omega)
    ⟨ids,fun b ne => cover b (fun e => ne ((order b).2.1.mp e))⟩ gi

private theorem binaryBudget {k : Nat} (hk : 2≤k) :
    budget k (k^27) k (10*k^25) (2*k^25) ≤ 2^(80*k^28) := by
  have kp : 0<k := by omega
  have p2 : 0<2 := by decide
  have k2 : k ≤ 2^k := Nat.le_of_lt (Nat.lt_two_pow_self)
  have e (a : Nat) : k^a ≤ 2^(k*a) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left k2 _
  have plus {x y : Nat} (h : x≤2^y) : x+1≤2^(y+1) := by
    rw [Nat.pow_succ]
    have : 0<2^y := Nat.pow_pos p2
    omega
  have tags : 8^(k^27*k) ≤ 2^(3*k^28) := by
    rw [Nat.pow_mul 2 3,show k^27*k=k^28 from (Nat.pow_succ _ _).symm]
    exact Nat.le_refl _
  have whole : 1+k^27*k*(k-1)^2 ≤ 2^(31*k^28) := by
    have h : k^27*k*(k-1)^2 ≤ k^30 := by
      rw [show k^30=k^28*k^2 from Nat.pow_add k 28 2,show k^27*k=k^28 from (Nat.pow_succ _ _).symm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    rw [Nat.add_comm]
    apply Nat.le_trans (plus (Nat.le_trans h (e 30)))
    have le : k≤k^28 := by simpa using Nat.pow_le_pow_right kp (by decide : 1≤28)
    exact Nat.pow_le_pow_right p2 (by omega)
  have energies : (k*k^2+1)^(k^27) ≤ 2^(4*k^28) := by
    have h : k*k^2+1 ≤ 2^(4*k) := by
      rw [show k*k^2=k^3 from Nat.pow_succ'.symm]
      exact Nat.le_trans (plus (e 3)) (Nat.pow_le_pow_right p2 (by omega))
    apply Nat.le_trans (Nat.pow_le_pow_left h _)
    rw [← Nat.pow_mul,show 4*k*k^27=4*k^28 by rw [Nat.mul_assoc,← Nat.pow_succ']]
    exact Nat.le_refl _
  have saved : (k^k)^(10*k^25) ≤ 2^(10*k^28) := by
    apply Nat.le_trans (Nat.pow_le_pow_left (e k) _)
    rw [← Nat.pow_mul,show k*k*(10*k^25)=10*k^27 by
      rw [show k^27=k^2*k^25 from Nat.pow_add k 2 25,Nat.pow_two]; ac_rfl]
    exact Nat.pow_le_pow_right p2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right kp (by decide)))
  have close : (k^27*k^k)^(2*k^25)+1 ≤ 2^(31*k^28) := by
    have h : k^27*k^k ≤ 2^(15*k^2) := by
      apply Nat.le_trans (Nat.mul_le_mul (e 27) (e k))
      rw [← Nat.pow_add,Nat.pow_two]
      have := Nat.mul_le_mul_left k hk
      exact Nat.pow_le_pow_right p2 (by omega)
    have step := Nat.pow_le_pow_left h (2*k^25)
    rw [← Nat.pow_mul] at step
    apply Nat.le_trans (plus step)
    rw [show 15*k^2*(2*k^25)=30*k^27 by
      rw [show k^27=k^2*k^25 from Nat.pow_add k 2 25,show 30=15*2 by decide]; ac_rfl]
    have := Nat.pow_le_pow_right kp (by decide : 27≤28)
    have : 0<k^28 := Nat.pow_pos kp
    exact Nat.pow_le_pow_right p2 (by omega)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul tags whole)
    (Nat.mul_le_mul (Nat.mul_le_mul energies saved) close))
  simp only [← Nat.pow_add]
  exact Nat.pow_le_pow_right p2 (by omega)

/-- The grid has k^27 blocks, each with k^3 possible positive thresholds.
    The selector is the sole non-arithmetic input. -/
theorem at_scale {k : Nat} (hk : 2≤k) (odd : k%2=1) (size : N≤k^(k^28))
    {T : (Fin (k^27) → Fin (k*k^2+1)) → Fin (10*k^25) → Fin (k^27)}
    (sel : Selects T (2*k^25)) : Jsp158.h N ≤ 2^(80*k^28) := by
  have cap : N≤k^(k^27*k) := by rw [← Nat.pow_succ]; exact size
  exact Nat.le_trans (h_le odd (Nat.pow_pos (by omega)) cap sel) (binaryBudget hk)

#print axioms h_le
#print axioms at_scale
end PathWeaverFormal.BlockSelector
