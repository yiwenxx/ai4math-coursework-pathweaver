import PathWeaverFormal.PairConflict
import PathWeaverFormal.Roth.Sums

/-! Three complementary pairs and the integer energy of a regular simplex.
The grid includes the diagonal. All three companion maps send a diagonal
entry to a loop, accounting for exactly 3 * r^2 * m in the identity. -/
namespace PathWeaverFormal.CompanionEnergy
open PairConflict Roth Sift Jsp158
noncomputable section

def source (m i : Nat) := 2*m+2*i
def K (c : Nat → Nat) (x y : Nat) : Int := if c x = c y then 1 else 0
def probe (c : Nat → Nat) (r j x : Nat) : Int :=
  (r : Int) * (if c x = j then 1 else 0) - 1

def three (f : Nat → Int) (a t : Nat) : Int :=
  f (a+4*t) * f (a+6*t) + f (a+t) * f (a+3*t) +
  f (a-2*t) * f (a+4*t)

def energy (m : Nat) (c : Nat → Nat) (f : Nat → Int) :=
  sm (grid (List.range m) (List.range m)) fun p =>
    K c (source m p.1) (source m p.2) *
      three f (source m (min p.1 p.2)) (max p.1 p.2 - min p.1 p.2)

def mass (m : Nat) (c : Nat → Nat) :=
  sm (grid (List.range m) (List.range m)) fun p =>
    K c (source m p.1) (source m p.2)

variable {N m r a t : Nat} {c : Nat → Nat}

theorem companions (ok : Legal N c) (pos : 0<t) (lo : 2*t≤a)
    (hi : a+6*t<N) (same : c a=c (a+2*t)) :
    c (a+4*t) ≠ c (a+6*t) ∧ c (a+t) ≠ c (a+3*t) ∧
    c (a-2*t) ≠ c (a+4*t) := by
  have h₁ := ok a (2*t) (by omega) (by omega)
  have h₂ := ok a t pos (by omega)
  have h₃ := ok (a-2*t) (2*t) (by omega) (by omega)
  rw [show a+2*(2*t)=a+4*t by omega, show a+3*(2*t)=a+6*t by omega] at h₁
  rw [show a-2*t+2*t=a by omega, show a-2*t+2*(2*t)=a+2*t by omega,
    show a-2*t+3*(2*t)=a+4*t by omega] at h₃
  unfold AtLeastThreeColors at *
  grind only

private theorem dot {x y : Nat} (bd : Bounded N r c) (hx : x<N) (hy : y<N) :
    sm (List.range r) (fun j => probe c r j x * probe c r j y) =
      (r : Int)*r*K c x y - r := by
  let u (z j : Nat) : Int := if c z=j then 1 else 0
  have unit (z : Nat) (hz : z<N) : sm (List.range r) (u z)=1 := by
    rw [sm.single List.nodup_range (List.mem_range.mpr (bd z hz))
      (by intro i _ h; simp [u,Ne.symm h])]
    simp [u]
  have cross : sm (List.range r) (fun j => u x j * u y j)=K c x y := by
    rw [sm.single List.nodup_range (List.mem_range.mpr (bd x hx))
      (by intro i _ h; simp [u,Ne.symm h])]
    simp [u,K,eq_comm]
  have expand (j : Nat) : probe c r j x * probe c r j y =
      (r : Int)*r*(u x j*u y j) - r*u x j - r*u y j + 1 := by
    unfold probe u
    grind only
  simp only [expand,sm.add,sm.sub,sm.mul,cross,unit x hx,unit y hy,sm.const,
    List.length_range]
  grind only

private theorem local_sum (bd : Bounded N r c) (ok : Legal N c)
    (lo : 2*t≤a) (hi : a+6*t<N) :
    sm (List.range r) (fun j => K c a (a+2*t)*three (probe c r j) a t) =
      (3*(r : Int)*r)*(if t=0 then 1 else 0) - 3*r*K c a (a+2*t) := by
  unfold three
  rw [sm.mul,sm.add,sm.add,dot bd (by omega) (by omega),
    dot bd (by omega) (by omega),dot bd (by omega) (by omega)]
  by_cases ht : t=0
  · subst t
    simp [K]
    <;> grind only
  by_cases he : c a=c (a+2*t)
  · obtain ⟨h₁,h₂,h₃⟩ := companions ok (by omega) lo hi he
    simp [K,ht,he,h₁,h₂,h₃]
    <;> grind only
  · simp [K,he,ht]

theorem identity (size : 8*m≤N) (bd : Bounded N r c) (ok : Legal N c) :
    sm (List.range r) (fun j => energy m c (probe c r j)) =
      3*(r : Int)*r*m - 3*r*mass m c := by
  let xs := List.range m
  have diag : sm (grid xs xs) (fun p => if p.1=p.2 then (1:Int) else 0) = (m:Int) := by
    rw [sm.grid_sum]
    have row (i : Nat) (hi : i ∈ xs) :
        sm xs (fun j => if i=j then (1:Int) else 0)=1 := by
      rw [sm.single List.nodup_range hi (by intro j _ ne; simp [Ne.symm ne])]
      simp
    rw [sm.eq (g:=fun _ => (1:Int)) row,sm.const]
    simp [xs]
  unfold energy mass
  rw [sm.swap,← diag,← sm.mul,← sm.mul,← sm.sub]
  apply sm.eq
  rintro ⟨i,j⟩ mem
  obtain ⟨hi,hj⟩ := grid_mem.mp mem
  simp only [List.mem_range] at hi hj
  dsimp
  have symm : K c (source m i) (source m j) =
      K c (source m (min i j)) (source m (min i j)+2*(max i j-min i j)) := by
    rcases Nat.le_total i j with h|h
    · rw [Nat.min_eq_left h,Nat.max_eq_right h,
        show source m i+2*(j-i)=source m j by unfold source; omega]
    · rw [Nat.min_eq_right h,Nat.max_eq_left h,
        show source m j+2*(i-j)=source m i by unfold source; omega]
      simp [K,eq_comm]
  simp only [symm]
  rw [local_sum bd ok (by unfold source; omega) (by unfold source; omega)]
  simp only [show max i j-min i j=0 ↔ i=j by omega]

theorem optimal (size : 8*m≤N) :
    ∃ c, Bounded N (h N) c ∧ Legal N c ∧
      sm (List.range (h N)) (fun j => energy m c (probe c (h N) j)) =
        3*(h N : Int)*(h N)*m - 3*(h N : Int)*mass m c := by
  obtain ⟨f,bd,ok⟩ := color_iff.mp (Nat.le_refl (h N))
  exact ⟨f,bd,ok,identity size bd ok⟩

private theorem nonneg_sum {xs : List Nat} {f : Nat → Int}
    (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ sm xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    rw [sm.cons]
    exact Int.add_nonneg (h _ (by simp)) (ih (fun j hj => h _ (by simp [hj])))

theorem mass_bound (size : 8*m≤N) (bd : Bounded N r c) (pos : 0<r) :
    (m : Int)*m ≤ r*mass m c := by
  let xs := List.range m
  let w (j i : Nat) := probe c r j (source m i)
  have square (z : Int) : 0 ≤ z*z := by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    have hn : 0 ≤ -z := by omega
    have hsq := Int.mul_nonneg hn hn
    rw [show (-z)*(-z)=z*z by grind only] at hsq
    exact hsq
  have sq : 0 ≤ sm (List.range r) (fun j => sm xs (w j) * sm xs (w j)) :=
    nonneg_sum (fun j _ => square _)
  simp only [sm.product] at sq
  have convert : sm (List.range r) (fun j =>
      sm xs (fun i => sm xs (fun l => w j i * w j l))) =
      (r : Int)*r*mass m c - (m : Int)*((m:Int)*r) := by
    rw [sm.swap]
    have row (i) (hi : i ∈ xs) :
        sm (List.range r) (fun j => sm xs (fun l => w j i * w j l)) =
          sm xs (fun l => (r : Int)*r*K c (source m i) (source m l) - r) := by
      rw [sm.swap]
      apply sm.eq
      intro l hl
      simp only [xs,List.mem_range] at hi hl
      exact dot bd (by unfold source; omega) (by unfold source; omega)
    rw [sm.eq row]
    unfold mass
    rw [sm.grid_sum]
    simp only [sm.sub,sm.mul,sm.const,xs,List.length_range]
  rw [convert] at sq
  have rp : (0:Int)<r := by omega
  apply Int.le_of_mul_le_mul_left _ rp
  grind only

/-- The diagonal loops are included. Even with those positive terms,
one of the color probes has strictly negative energy once m > r². -/
theorem negative (size : 8*m≤N) (bd : Bounded N r c) (ok : Legal N c)
    (pos : 0<r) (long : r*r<m) :
    ∃ j<r, energy m c (probe c r j)<0 := by
  apply Classical.byContradiction
  intro no
  have nn : 0 ≤ sm (List.range r) (fun j => energy m c (probe c r j)) :=
    nonneg_sum (fun j hj => Int.le_of_not_gt
      (fun lt => no ⟨j,List.mem_range.mp hj,lt⟩))
  rw [identity size bd ok] at nn
  have lb := mass_bound size bd pos
  have large : (r:Int)*r < m := by omega
  have strict := Int.mul_lt_mul_of_pos_right large (show (0:Int)<m by omega)
  grind only

#print axioms negative
#print axioms optimal
end
end PathWeaverFormal.CompanionEnergy
