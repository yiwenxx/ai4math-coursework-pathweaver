import PathWeaverFormal.Alternating.Faces
import PathWeaverFormal.SiftRectangles

/-! Far shells in the integer cube. A single-coordinate replacement costs at most one unit of squared radius. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Sift Empirical ProjectionTails

variable {n e r a Q : Nat} {x : Point n}

def band (n e r : Nat) (x : Point n) := n*weight e ≤ norm x+r*weight e
noncomputable def layer (n e r : Nat) := pick (box n (side e)) (band n e r)
noncomputable def volume (n e r : Nat) := (layer n e r).length

theorem in_layer : x∈layer n e r ↔ Inside (side e) x ∧ band n e r x := by
  rw [layer,picked,mem_box]

theorem le_norm (h : Inside (side e) x) : norm x≤n*weight e := by
  have l (i : Fin n) : sq (x i)≤weight e := Nat.mul_le_mul (h i) (h i)
  simpa only [norm,total_const,List.length_finRange] using total_mono (List.finRange n) l

theorem layer_nd (n e r : Nat) : (layer n e r).Nodup := nodup_pick _ (box_nd _ _)
theorem disk_le (n e r : Nat) : volume n e r ≤ volume n e n := by
  apply List.Nodup.length_le_of_subset (layer_nd _ _ _)
  intro v t
  exact in_layer.mpr ⟨(in_layer.mp t).1,by unfold band;omega⟩

theorem full (n e : Nat) : 0<volume n e n := by
  apply List.length_pos_of_mem (a:=fun _ : Fin n => (0:Int))
  exact in_layer.mpr ⟨fun _ => Nat.zero_le _,by unfold band;omega⟩

def Best (n e Q r : Nat) : Prop :=
  ∀ t, volume n e t * Q^r ≤ volume n e r * Q^t

theorem best (n e : Nat) (hq : 0<Q) :
    ∃ r, r≤n ∧ 0<volume n e r ∧ Best n e Q r := by
  obtain ⟨r,le,h⟩ := Shell.maximum (volume n e) hq n
  have z := Nat.lt_of_lt_of_le (Nat.mul_pos (full n e) (Nat.pow_pos hq)) (h n (Nat.le_refl _))
  refine ⟨r,le,Nat.pos_of_mul_pos_right z,fun t => ?_⟩
  by_cases low : t≤n
  · exact h t low
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (disk_le n e t)) (Nat.le_trans
      (h n (Nat.le_refl _)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))))

theorem Best.expand (opt : Best n e Q r) (hq : 0<Q) {t k : Nat} (l : t≤r+k) :
    volume n e t ≤ volume n e r*Q^k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=r) hq)
  rw [Nat.mul_assoc,← Nat.pow_add]
  exact Nat.le_trans (opt t) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega)))

theorem Best.extreme (opt : Best n e Q (r+1)) (hq : 0<Q) :
    Q*volume n e r ≤ volume n e (r+1) := by
  have a := opt r
  rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_comm (volume n e r) Q] at a
  exact Nat.le_of_mul_le_mul_right a (Nat.pow_pos hq)

private def put (i : Fin n) (u : Int) (x : Point n) : Point n :=
  fun j => if j=i then u else x j

private theorem replace_norm (i : Fin n) (u : Int) (h : Inside (side e) x) :
    norm x≤norm (put i u x)+weight e := by
  have le (j : Fin n) :
      sq (x j) ≤ sq (put i u x j)+(@ite Nat (j=i) (propDecidable _) 1 0)*weight e := by
    unfold put
    by_cases a : j=i
    · rw [a,ite_eq_left rfl,ite_eq_left rfl,Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul (h i) (h i)) (Nat.le_add_left _ _)
    · rw [ite_eq_right a,ite_eq_right a,Nat.zero_mul,Nat.add_zero]
      exact Nat.le_refl _
  have l := total_mono (List.finRange n) le
  have eq : total (List.finRange n) (fun j => (@ite Nat (j=i) (propDecidable _) 1 0)*weight e)≤weight e := by
    simp only [Nat.mul_comm _ (weight e),total_mul]
    have c : cnt (List.finRange n) (fun j => j=i)≤1 :=
      List.Nodup.length_le_of_subset (nodup_pick (fun j => j=i) (List.nodup_finRange n))
        (l₂:=[i]) (by intro u hu;exact List.mem_singleton.mpr (picked.mp hu).2)
    rw [← indicator (List.finRange n) (fun j => j=i)]
    simpa using Nat.mul_le_mul_left (weight e) c
  rw [total_add] at l
  exact Nat.le_trans l (Nat.add_le_add_left eq _)

private theorem fixed_lt (i : Fin n) (z : Int) (u : Int) (hu : u.natAbs≤side e) :
    cnt (layer n e r) (fun x => x i=z) ≤ cnt (layer n e (r+1)) (fun x => x i=u) := by
  let xs := pick (layer n e r) (fun x => x i=z)
  have h : (xs.map (put i u)).Nodup := by
    apply map_nodup (nodup_pick _ (layer_nd _ _ _))
    intro x hx y hy eq
    have a := (picked.mp hx).2
    have b := (picked.mp hy).2
    funext j
    by_cases t : j=i
    · rw [t,a,b]
    · simpa [put,t] using congrFun eq j
  rw [← length_pick,← length_pick,← List.length_map (f:=put i u)]
  apply List.Nodup.length_le_of_subset h
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨b,s⟩ := in_layer.mp (picked.mp hx).1
  refine picked.mpr ⟨in_layer.mpr ⟨?_,?_⟩,by simp [put]⟩
  · intro j
    unfold put;split
    · exact hu
    · exact b j
  · have := replace_norm i u b
    unfold band at *
    rw [Nat.succ_mul]
    omega

theorem fixed (n e r : Nat) (i : Fin n) (z : Int) :
    (2*side e+1)*cnt (layer n e r) (fun x => x i=z) ≤ volume n e (r+1) := by
  have pos : (interval (side e)).length=2*side e+1 := by simp [interval]
  have low (u) (hu : u∈interval (side e)) := fixed_lt (e:=e) (r:=r) i z u (by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu; have := List.mem_range.mp hv;omega)
  have high (x : Point n) : cnt (interval (side e)) (fun u => x i=u) ≤ 1 := by
    have nd : (interval (side e)).Nodup :=
      map_nodup List.nodup_range (by intros;omega)
    exact List.Nodup.length_le_of_subset (nodup_pick (fun u => x i=u) nd)
      (l₂:=[x i]) (by intro u hu;exact List.mem_singleton.mpr (picked.mp hu).2.symm)
  have left : (interval (side e)).length * cnt (layer n e r) (fun x => x i=z) ≤
      total (interval (side e)) (fun u => cnt (layer n e (r+1)) (fun x => x i=u)) := by
    suffices ∀ ys, ys ⊆ interval (side e) →
        ys.length*cnt (layer n e r) (fun x => x i=z) ≤
        total ys (fun u => cnt (layer n e (r+1)) (fun x => x i=u)) from this _ (by simp)
    intro ys sub
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      rw [List.length_cons,Nat.succ_mul,total_cons,Nat.add_comm]
      exact Nat.add_le_add (low y (sub (by simp))) (ih (fun _ t => sub (List.mem_cons_of_mem _ t)))
  rw [pos,count_swap (interval (side e)) (layer n e (r+1)) (fun u x => x i=u)] at left
  apply Nat.le_trans left
  have l := total_mono (layer n e (r+1)) high
  rw [total_const,Nat.mul_one] at l
  exact l

end PathWeaverFormal.Alternating
