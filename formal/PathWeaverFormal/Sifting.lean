import PathWeaverFormal.SiftRectangles

/-!
Two outputs of sifting on a common incidence table. The parameter a is
the number of tests passed by each input, b is the size of the ambient
local set. No bound on the size of the global group enters the losses.
-/
namespace PathWeaverFormal.Sift
open Shell FiniteTables Empirical Classical
variable {α β σ : Type}
  {xs : List α} {ys : List β} {ss : List σ}
  {P : α → σ → Prop} {Q : β → σ → Prop}
  {a b v : Nat}

structure Scheme (xs : List α) (ys : List β) (ss : List σ)
    (P : α → σ → Prop) (Q : β → σ → Prop) (a b v : Nat) : Prop where
  px : 0<xs.length
  py : 0<ys.length
  pa : 0<a
  pb : 0<b
  pv : 0<v
  left : ∀ x ∈ xs, cnt ss (P x)=a
  right : ∀ y ∈ ys, cnt ss (Q y)=a
  start : xs.length*ys.length*(a^v*a^v) ≤ b^v*moment xs ys (joint ss P Q) v

theorem Scheme.mass (d : Scheme xs ys ss P Q a b v) :
    moment xs ys (joint ss P Q) v ≤
      2*total (trialsKept xs ys ss P Q a b v) (fun s => (rects xs ys P Q s).length) :=
  kept_pairs _ _ _ _ _ d.left d.right d.pb d.start

theorem Scheme.positive (d : Scheme xs ys ss P Q a b v) :
    0<total (trialsKept xs ys ss P Q a b v) (fun s => (rects xs ys P Q s).length) := by
  have pos := Nat.mul_pos (Nat.mul_pos d.px d.py)
    (Nat.mul_pos (Nat.pow_pos (n := v) d.pa) (Nat.pow_pos (n := v) d.pa))
  have h := Nat.lt_of_lt_of_le pos d.start
  have l := d.mass
  by_cases z : moment xs ys (joint ss P Q) v=0
  · rw [z,Nat.mul_zero] at h;omega
  · omega

theorem Scheme.nonempty (d : Scheme xs ys ss P Q a b v) :
    0<(trialsKept xs ys ss P Q a b v).length := by
  have p := d.positive
  apply Nat.pos_of_ne_zero
  intro h
  rw [List.eq_nil_of_length_eq_zero h] at p
  exact Nat.ne_of_gt p rfl

theorem cap (xs : List α) (ys : List β) (ss : List σ)
    (P : α → σ → Prop) (Q : β → σ → Prop) (a b v : Nat) (p : α × β) :
    cnt (trialsKept xs ys ss P Q a b v) (survive P Q p) ≤ joint ss P Q p^v := by
  rw [← hits]
  have filt {δ : Type} (ls : List δ) (A B : δ → Prop) : cnt (pick ls A) B ≤ cnt ls B := by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons l ls ih =>
      rw [pick_cons,cnt_cons]
      split
      · rw [cnt_cons];exact Nat.add_le_add_right ih _
      · exact Nat.le_trans ih (Nat.le_add_right _ _)
  exact filt _ _ _

private theorem clear_tilt {T G C n r s : Nat}
    (pos : 0<G) (half : T≤2*G) (tilt : G^(v+1)≤n*C^v)
    (avg : C*r≤G*s) : T*r^v ≤ 2*n*s^v := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ half)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := v) pos)
  calc
    _ = G^(v+1)*r^v := by rw [Nat.pow_succ];ac_rfl
    _ ≤ n*C^v*r^v := Nat.mul_le_mul_right _ tilt
    _ = n*(C*r)^v := by rw [Nat.mul_pow];ac_rfl
    _ ≤ n*(G*s)^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left avg _)
    _ = _ := by rw [Nat.mul_pow];ac_rfl

/-- One retained rectangle has joint-count mean at least 2^(-1/v)
times the v-th moment norm. Both sides keep at least (a/b)^v/4. -/
theorem high_mean (d : Scheme xs ys ss P Q a b v) :
    ∃ s ∈ samples ss v, Eligible xs ys P Q a b s ∧
      moment xs ys (joint ss P Q) v * (rects xs ys P Q s).length^v ≤
        2*(grid xs ys).length * total (rects xs ys P Q s) (joint ss P Q)^v := by
  let f := joint ss P Q
  let ts := trialsKept xs ys ss P Q a b v
  let size := fun s : Fin v → σ => (rects xs ys P Q s).length
  let score := fun s : Fin v → σ => total (rects xs ys P Q s) f
  let g := fun p => cnt ts (survive P Q p)
  let G := total ts size
  let C := total ts score
  have tilt : G^(v+1) ≤ (grid xs ys).length*C^v := by
    unfold G C size score
    rw [pairs,weights]
    exact PowerMean.tilt f g _ d.pv (fun p _ => cap _ _ _ _ _ _ _ _ p)
  obtain ⟨s,hs,h⟩ := PowerMean.choose ts (fun s => C*size s) (fun s => G*score s)
    d.nonempty (by
      rw [total_mul,total_mul]
      exact Nat.le_of_eq (Nat.mul_comm C G))
  obtain ⟨mem,ok⟩ := picked.mp hs
  exact ⟨s,mem,ok,clear_tilt d.positive d.mass tilt h⟩

def lowAt (l : Nat) (xs : List α) (ys : List β) (f : α × β → Nat) (v : Nat) (p : α × β) :=
  (grid xs ys).length*(2^(l+1)*f p^v) ≤ moment xs ys f v

/-- Another retained rectangle contains at most 2^(-l) of pairs
at or below the threshold 2^(-(l+1)/v) times the original moment norm. -/
theorem frequentAt (l : Nat) (d : Scheme xs ys ss P Q a b v) :
    ∃ s ∈ samples ss v, Eligible xs ys P Q a b s ∧
      2^l * cnt (rects xs ys P Q s) (lowAt l xs ys (joint ss P Q) v) ≤
        (rects xs ys P Q s).length := by
  let f := joint ss P Q
  let ts := trialsKept xs ys ss P Q a b v
  let size := fun s : Fin v → σ => (rects xs ys P Q s).length
  let miss := fun s : Fin v → σ => cnt (rects xs ys P Q s) (lowAt l xs ys f v)
  let g := fun p => cnt ts (survive P Q p)
  let M := moment xs ys f v
  let n := (grid xs ys).length
  have pn : 0<n := by unfold n;rw [grid_length];exact Nat.mul_pos d.px d.py
  have small : 2^(l+1)*total ts miss ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ pn
    unfold miss
    simp only [indicator]
    rw [weights,← Nat.mul_assoc,← total_mul]
    change _ ≤ (grid xs ys).length * M
    rw [← total_const (grid xs ys) M]
    apply total_mono
    intro p
    change n*2^(l+1)*((if lowAt l xs ys f v p then 1 else 0)*g p) ≤ M
    by_cases l : lowAt l xs ys f v p
    · rw [ite_eq_left l,Nat.one_mul,Nat.mul_assoc]
      apply Nat.le_trans _ l
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cap _ _ _ _ _ _ _ _ p))
    · simp [l]
  have enough : M ≤ 2*total ts size := d.mass
  obtain ⟨s,hs,h⟩ := PowerMean.choose ts (fun s => 2^l*miss s) size d.nonempty
    (by rw [total_mul];rw [Nat.pow_succ',Nat.mul_assoc] at small;omega)
  obtain ⟨mem,ok⟩ := picked.mp hs
  exact ⟨s,mem,ok,h⟩

def low (xs : List α) (ys : List β) (f : α × β → Nat) (v : Nat) (p : α × β) :=
  (grid xs ys).length*(2^32*f p^v) ≤ moment xs ys f v

/-- Another retained rectangle contains at most 2^(-31) of pairs
at or below the threshold 2^(-32/v) times the original moment norm. -/
theorem frequent (d : Scheme xs ys ss P Q a b v) :
    ∃ s ∈ samples ss v, Eligible xs ys P Q a b s ∧
      2^31 * cnt (rects xs ys P Q s) (low xs ys (joint ss P Q) v) ≤
        (rects xs ys P Q s).length := by
  exact frequentAt 31 d

#print axioms high_mean
#print axioms frequent
end PathWeaverFormal.Sift
