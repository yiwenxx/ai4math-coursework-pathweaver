import PathWeaverFormal.Alternating.Expansion

/-! Sample tables for the reverse direction. The inner points supply the primary labels. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette IsolatedSamples

variable {β : Type} {m n e r a C g d Z B H : Nat}

abbrev Board (n H Z : Nat) := Draw (Option (Point n)) H Z

def danger (e r : Nat) (x : Point n) (v : Board n H Z) :=
  Hit (holds (fun y => deep e r (offset x y))) v
def usable (a e Q r C : Nat) (x : Point n) (v : Board n H Z) :=
  Useful (holds (fun y => near a e Q r (offset x y)))
    (holds (fun y => expanded a e Q r C (offset x y))) v ∧ ¬ danger e r x v

theorem tables (xs : List β) (V : β → Cloud m n)
    (hn : 0<n) (hg : 0<g) (e C : Nat) (dim : n≤2^(3*a)) (size : 4*xs.length≤2^d)
    (room : 2*d≤2^(3*m)) (bounded : ∀ x ∈ xs, ∀ i, Inside B (V x i)) :
    ∃ (r Z : Nat) (table : Fin (4^m*d) → Fin m → Board n (enlargement n a (ratio g) C) Z),
      ∀ x ∈ xs, (∃ i, ∀ j, usable a e (ratio g) r C (V x j) (table i j)) ∧
      cnt (List.finRange (4^m*d)) (fun i => Dense g (fun j => danger e r (V x j) (table i j))) < d := by
  have hq : 8≤q g := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤6*g)
    unfold q; omega
  obtain ⟨r,_,pos,opt⟩ := best n e (ratio_pos g)
  let centers := box n (B+side e)
  have nz : 0<centers.length := by rw [box_len]; exact Nat.pow_pos (Nat.succ_pos _)
  let Y := supply n a e (ratio g) r
  have hy : 0<Y := by
    have := abundant opt (ratio_pos g) dim
    unfold Y supply;omega
  let H := enlargement n a (ratio g) C
  have hh : 0<H := enlargement_pos hn (ratio_pos g) a C
  let pool := draws (pad centers Y H) H centers.length
  have full : 0<pool.length := by
    unfold pool draws
    rw [length_samples,length_samples,pad_len centers hy hh]
    exact Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh) hy) nz))
  have est (x) (hx : x ∈ xs) (i : Fin m) :
      pool.length ≤ 4*cnt pool (usable a e (ratio g) r C (V x i)) ∧
      q g*cnt pool (danger e r (V x i)) ≤ 2*pool.length := by
    obtain ⟨mid,big,small⟩ := volume_at hn opt dim C (bounded x hx i)
    exact prob centers (fun p => near a e (ratio g) r (offset (V x i) p))
      (fun p => expanded a e (ratio g) r C (offset (V x i) p))
      (fun p => deep e r (offset (V x i) p))
      (fun p h => ⟨_,h,by rw [LatticeNet.dist_same];exact Nat.zero_le _⟩) nz hy hh hq mid big small
  obtain ⟨f,h⟩ := product pool xs (fun x i => usable a e (ratio g) r C (V x i))
    (fun x i => danger e r (V x i)) full hg size room
    (fun x hx i => (est x hx i).1) (fun x hx i => (est x hx i).2)
  exact ⟨r,centers.length,f,h⟩

theorem parabola {w x y z : Point n} (line : Line w x y z) (p : Point n) :
    norm (offset w p)+norm (offset y p)=2*norm (offset x p)+2*dist x y := by
  have eq (i : Fin n) :
      sq (offset w p i)+sq (offset y p i)=2*sq (offset x p i)+2*sq (x i-y i) := by
    have hw : w i=2*x i-y i := by have := line i;omega
    unfold offset
    rw [hw]
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,sq_cast]
    grind only
  unfold dist norm
  rw [← total_mul,← total_mul,← total_add,← total_add]
  exact congrArg _ (funext eq)

theorem offset_dist (x y p : Point n) : dist (offset x p) (offset y p)=dist x y := by
  unfold dist;apply congrArg;funext i;unfold offset;omega

theorem detect {w x y z p : Point n} (line : Line w x y z) (lo : weight e≤dist x y)
    (hx : band n e r (offset x p)) (hy : Inside (side e) (offset y p))
    (ok : ¬deep e r (offset y p))
    (extend : ∀ i, (2*offset x p i-offset y p i).natAbs≤side e) :
    deep e r (offset w p) := by
  constructor
  · intro i
    rw [show offset w p i=2*offset x p i-offset y p i by
      have := line i;unfold offset;omega]
    exact extend i
  · have h : ¬n*weight e+weight e≤norm (offset y p)+r*weight e := fun b => ok ⟨hy,b⟩
    have := parabola line p
    unfold band at hx
    omega

end PathWeaverFormal.Alternating
