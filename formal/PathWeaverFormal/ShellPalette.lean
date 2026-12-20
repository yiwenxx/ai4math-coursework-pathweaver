import PathWeaverFormal.LatticeBalls
import PathWeaverFormal.ShellTables
import PathWeaverFormal.DigitPalette

/-!
One squared-step scale. This finite variant of the thin-shell construction
in 555tery's research log 32 uses an extremal lattice-ball volume and
isolated sampling buckets. An inner hit need not be a moderate block.
-/
namespace PathWeaverFormal.Shell
open Classical FiniteTables IsolatedSamples ShellTables DigitPalette
variable {α β : Type} {m n g d k C B w r H Z : Nat}

def Dense (g : Nat) (P : Fin m → Prop) := m ≤ g*cnt (List.finRange m) P
def q (g : Nat) := 2*2^(6*g)
def buckets (g k C : Nat) := q g ^ jump k C
def cost (m g k C d : Nat) := (4^m*d)*(8*buckets g k C)^m

theorem product (xs : List α) (inputs : List β)
    (L R : β → Fin m → α → Prop) (nonempty : 0<xs.length)
    (hg : 0<g) (size : 4*inputs.length≤2^d) (room : 2*d≤2^(3*m))
    (high : ∀ x ∈ inputs, ∀ j, xs.length≤4*cnt xs (L x j))
    (low : ∀ x ∈ inputs, ∀ j, q g*cnt xs (R x j)≤2*xs.length) :
    ∃ table : Fin (4^m*d) → Fin m → α, ∀ x ∈ inputs,
      (∃ i, ∀ j, L x j (table i j)) ∧
      cnt (List.finRange (4^m*d)) (fun i => Dense g (fun j => R x j (table i j))) < d := by
  let P (x : β) (v : Fin m → α) := ∀ j, L x j (v j)
  let A (x : β) (v : Fin m → α) := Dense g (fun j => R x j (v j))
  apply batch (A := 4^m) (samples xs m) inputs P A (by rw [length_samples]; exact Nat.pow_pos nonempty)
    (Nat.pow_pos (by decide)) size (fun x hx => all_rows _ _ (high x hx))
  intro x hx
  let t := (m+g-1)/g
  have threshold (z : Nat) : m≤g*z ↔ t≤z := by
    have eq := Nat.div_add_mod (m+g-1) g
    have lt := Nat.mod_lt (m+g-1) hg
    change g*t+(m+g-1)%g=m+g-1 at eq
    constructor
    · intro h
      apply Nat.le_of_not_gt
      intro h'
      have le := Nat.mul_le_mul_left g h'
      rw [Nat.mul_succ] at le
      omega
    · intro h
      have le := Nat.mul_le_mul_left g h
      omega
  have tall := (threshold t).mpr (Nat.le_refl _)
  have bound (i) : 2^(6*g)*cnt xs (R x i) ≤ xs.length := by
    have h := low x hx i
    unfold q at h
    rw [Nat.mul_assoc] at h
    omega
  have le := rare_rows xs (R x) bound t
  have test : A x=(fun v => t≤totalHits (R x) v) :=
    funext (fun v => propext (threshold _))
  rw [← Nat.pow_mul,Nat.mul_pow] at le
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n := m))
  rw [← Nat.mul_assoc,test,length_samples]
  apply Nat.le_trans _ le
  apply Nat.mul_le_mul_right
  calc
    _ = 2^m*(2^2)^m*(2*d) := by rw [show (2:Nat)^2=4 by decide]; ac_rfl
    _ ≤ 2^m*(2^2)^m*2^(3*m) := Nat.mul_le_mul_left _ room
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,Nat.mul_assoc 6]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private abbrev Board (n H Z : Nat) := Draw (Option (Point n)) H Z
private def near (r w : Nat) (x y : Point n) := dist x y≤r*w
private def low (r w : Nat) (x y : Point n) := dist x y+w≤r*w
private def danger (r w : Nat) (x : Point n) (v : Board n H Z) :=
  Hit (holds (low r w x)) v
private def usable (r w k C : Nat) (x : Point n) (v : Board n H Z) :=
  Useful (holds (near r w x)) (holds (near (r+jump k C) w x)) v ∧ ¬ danger r w x v

private theorem sample_pool (hn : 0<n) (hg : 0<g) (hw : 0<w) (C k B : Nat) :
    ∃ (r Z : Nat) (pool : List (Board n (buckets g k C) Z)), r≤n ∧ 0<pool.length ∧
      ∀ x, Inside B x → pool.length ≤ 4*cnt pool (usable r w k C x) ∧
        q g*cnt pool (danger r w x) ≤ 2*pool.length := by
  have hq : 16≤q g := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤6*g)
    unfold q; omega
  obtain ⟨r,X,Y,top,hy,vol⟩ := good_radius hn hw hq (jump k C) B
  let centers := box n X
  have nz : 0<centers.length := by rw [box_len]; exact Nat.pow_pos (Nat.succ_pos _)
  let H := buckets g k C
  have hh : 0<H := Nat.pow_pos (by omega : 0<q g)
  let pool := draws (pad centers Y H) H centers.length
  have full : 0<pool.length := by
    unfold pool draws
    rw [length_samples,length_samples,pad_len centers hy hh]
    exact Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh) hy) nz))
  refine ⟨r,centers.length,pool,top,full,?_⟩
  intro x hx
  obtain ⟨small,mid,big⟩ := vol _ hx
  exact prob centers (near r w x) (near (r+jump k C) w x) (low r w x)
    (fun _ h => Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) nz hy hh
    (by omega : 8≤q g) small big mid

private theorem tables (xs : List β) (V : β → Cloud m n)
    (hn : 0<n) (hg : 0<g) (hw : 0<w) (C k : Nat) (size : 4*xs.length≤2^d)
    (room : 2*d≤2^(3*m)) (bounded : ∀ x ∈ xs, ∀ i, Inside B (V x i)) :
    ∃ (r Z : Nat) (table : Fin (4^m*d) → Fin m → Board n (buckets g k C) Z), r≤n ∧
      ∀ x ∈ xs, (∃ i, ∀ j, usable r w k C (V x j) (table i j)) ∧
      cnt (List.finRange (4^m*d)) (fun i => Dense g (fun j => danger r w (V x j) (table i j))) < d := by
  obtain ⟨r,Z,pool,top,full,guarantee⟩ := sample_pool hn hg hw C k B
  have est (x) (hx : x ∈ xs) (i : Fin m) := guarantee _ (bounded x hx i)
  obtain ⟨f,h⟩ := product pool xs (fun x i => usable r w k C (V x i))
    (fun x i => danger r w (V x i)) full hg size room
    (fun x hx i => (est x hx i).1) (fun x hx i => (est x hx i).2)
  exact ⟨r,Z,f,top,h⟩

private theorem detect {a b c z : Point n} (hk : 0<k) (small : r≤k^2)
    (line : Line a b c z) (lo : w≤dist b c) (hi : dist b c≤C*w)
    {v : Board n H Z} {i : Fin (8*H)}
    (left : Isolated (holds (near r w a)) (holds (near (r+jump k C) w a)) (v i))
    (right : Isolated (holds (near r w z)) (holds (near (r+jump k C) w z)) (v i)) :
    danger r w b v := by
  obtain ⟨j,⟨p,e,hp⟩,same⟩ := left
  obtain ⟨l,⟨s,f,hs⟩,_⟩ := right
  have eq := same l ⟨s,f,expanded line hk small hi hs⟩
  subst l
  have ps := Option.some.inj (e.symm.trans f)
  subst s
  exact ⟨i,j,p,e,deep line lo hp hs⟩

/-- A distribution of single-block labels. The marker is a predicate on
the point itself, so identical projected points have the same markers. -/
theorem detectors (hn : 0<n) (hg : 0<g) (hw : 0<w) (C B : Nat) (hk : 0<k) (dim : n≤k^2) :
    ∃ (α : Type) (pool : List α) (ok mark : Point n → α → Prop)
      (tag : Point n → α → Fin (8*buckets g k C)), 0<pool.length ∧
      (∀ x, Inside B x → pool.length≤4*cnt pool (ok x) ∧
        q g*cnt pool (mark x)≤2*pool.length) ∧
      ∀ a b c z v, Line a b c z → w≤dist b c → dist b c≤C*w →
        ok a v → ok z v → tag a v=tag z v → mark b v := by
  obtain ⟨r,Z,A,top,pos,bound⟩ := sample_pool hn hg hw C k B
  have hb : 0<8*buckets g k C :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
  let tag (x : Point n) (v : Board n (buckets g k C) Z) :=
    if h : usable r w k C x v then Classical.choose h.1 else ⟨0,hb⟩
  refine ⟨_,A,usable r w k C,danger r w,tag,pos,bound,?_⟩
  intro a b c z v line lo hi ha hz eq
  unfold tag at eq
  rw [dite_eq_left ha,dite_eq_left hz] at eq
  apply detect hk (Nat.le_trans top dim) line lo hi (Classical.choose_spec ha.1)
  rw [eq]
  exact Classical.choose_spec hz.1

def Moderate (C w : Nat) (b c : Cloud m n) (i : Fin m) :=
  w≤dist (b i) (c i) ∧ dist (b i) (c i)≤C*w

/-- The only information the inner vertex uses is a short list of tests.
    Every marked block has different outer and inner rows, even when that
    block itself lies outside the moderate range. -/
theorem one_scale (xs : List β) (V : β → Cloud m n)
    (hn : 0<n) (hg : 0<g) (hw : 0<w) (C : Nat) (hk : 0<k)
    (dim : n≤k^2) (hd : 0<d) (size : 4*xs.length≤2^d)
    (room : 2*d≤2^(3*m)) (bounded : ∀ x ∈ xs, ∀ i, Inside B (V x i)) :
    ∃ (f : β → Fin (cost m g k C d)) (tests : β → List (Fin m → Prop)),
      (∀ x ∈ xs, (tests x).length ≤ d) ∧
      ∀ a ∈ xs, ∀ b ∈ xs, ∀ c, ∀ z ∈ xs, (∀ i, Line (V a i) (V b i) (V c i) (V z i)) →
        Dense g (Moderate C w (V b) (V c)) → f a=f z →
        ∃ P ∈ tests b, Dense g P ∧ ∀ i, P i → V b i≠V c i := by
  obtain ⟨r,Z,F,top,ok⟩ := tables xs V hn hg hw C k size room bounded
  have hp : 0<4^m*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hb : 0<8*buckets g k C :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
  let choose (x : β) := if h : x ∈ xs then Classical.choose (ok x h).1 else ⟨0,hp⟩
  have good (x) (hx : x ∈ xs) (i) : usable r w k C (V x i) (F (choose x) i) := by
    unfold choose
    rw [dite_eq_left hx]
    exact Classical.choose_spec (ok x hx).1 i
  let lab (x : β) (i : Fin m) :=
    if h : x ∈ xs then Classical.choose (good x h i).1 else ⟨0,hb⟩
  let f x := join (choose x) (word m (lab x))
  let mark (x : β) (j : Fin (4^m*d)) (i : Fin m) := danger r w (V x i) (F j i)
  let indices x := (List.finRange (4^m*d)).filter (fun j =>
    @decide (Dense g (mark x j)) (propDecidable _))
  let tests x := (indices x).map (mark x)
  refine ⟨f,tests,?_,?_⟩
  · intro x hx
    unfold tests
    rw [List.length_map]
    exact Nat.le_of_lt (ok x hx).2
  intro a ha b hb' c z hz line active eq
  obtain ⟨idEq,labEq⟩ := join_inj eq
  have dense : Dense g (mark b (choose a)) := by
    apply Nat.le_trans active
    apply Nat.mul_le_mul_left
    apply cnt_mono
    intro i _ hit
    have h := congrFun (word_inj m labEq) i
    unfold lab at h
    rw [dite_eq_left ha,dite_eq_left hz] at h
    unfold mark
    apply detect hk (Nat.le_trans top dim) (line i) hit.1 hit.2
      (Classical.choose_spec (good a ha i).1)
    rw [h,idEq]
    exact Classical.choose_spec (good z hz i).1
  refine ⟨_,List.mem_map.mpr ⟨choose a,List.mem_filter.mpr
    ⟨by simp,@decide_eq_true _ (propDecidable _) dense⟩,rfl⟩,dense,?_⟩
  intro i bad equal
  have same := line_equal (line i) equal
  have block := (good a ha i).2
  rw [same] at block
  exact block bad

#print axioms one_scale
end PathWeaverFormal.Shell
