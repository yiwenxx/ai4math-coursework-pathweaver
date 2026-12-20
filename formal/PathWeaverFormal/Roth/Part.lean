import PathWeaverFormal.Roth.Gram

/-!
A nonempty finite subset of a cyclic group, enumerated without repetition.
Densities and probability weights refer to counting measure.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables Sift
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

structure Part (n : Nat) where
  xs : List (G n)
  nd : xs.Nodup
  pos : 0<xs.length

namespace Part
variable {n : Nat} {X Y Z : Part n} {x : G n} {f g : G n → Real}

instance : Membership (G n) (Part n) := ⟨fun X t => t ∈ X.xs⟩
instance : HasSubset (Part n) := ⟨fun X Y => X.xs ⊆ Y.xs⟩
theorem mem {x : G n} : x ∈ X.xs ↔ x ∈ X := Iff.rfl
theorem sub {X Y : Part n} : X ⊆ Y ↔ ∀ ⦃t⦄, t ∈ X → t ∈ Y := Iff.rfl
theorem self (X : Part n) : X ⊆ X := fun _ h => h
theorem trans (h : X ⊆ Y) (l : Y ⊆ Z) : X ⊆ Z := fun _ hx => l (h hx)

def select (P : G n → Prop) (ok : ∃ x, P x) : Part n where
  xs := pick (space n) P
  nd := nodup_pick _ (List.nodup_finRange _)
  pos := by
    obtain ⟨t,h⟩ := ok
    exact List.length_pos_of_mem (picked.mpr ⟨List.mem_finRange t,h⟩)

@[simp] theorem selected {P : G n → Prop} {ok : ∃ x, P x} :
    x ∈ select P ok ↔ P x := by
  change x ∈ pick _ _ ↔ _
  rw [picked]
  exact ⟨And.right,fun h => ⟨List.mem_finRange _,h⟩⟩

def keep (X : Part n) (P : G n → Prop) (ok : 0<cnt X.xs P) : Part n :=
  ⟨pick X.xs P,nodup_pick _ X.nd,ok⟩

@[simp] theorem kept {P : G n → Prop} {ok : 0<cnt X.xs P} :
    x ∈ X.keep P ok ↔ x ∈ X ∧ P x := picked

def image (X : Part n) (p : G n → G n) (inj : Function.Injective p) : Part n where
  xs := X.xs.map p
  nd := map_nodup X.nd (fun _ _ _ _ e => inj e)
  pos := by rw [List.length_map];exact X.pos

theorem in_image {p : G n → G n} {inj : Function.Injective p} :
    x ∈ X.image p inj ↔ ∃ t ∈ X, p t=x := List.mem_map

theorem len_image (X : Part n) (p : G n → G n) (inj : Function.Injective p) :
    (X.image p inj).xs.length=X.xs.length := List.length_map p

def size (X : Part n) : Real := X.xs.length
def wt (X : Part n) : Real := X.size⁻¹
def mu (X : Part n) (x : G n) : Real := if x ∈ X then X.wt else 0
def avg (X : Part n) (f : G n → Real) : Real := X.wt*sm X.xs f

theorem length_le (sub : X ⊆ Y) : X.xs.length≤Y.xs.length :=
  List.Nodup.length_le_of_subset X.nd sub
theorem size_le (sub : X ⊆ Y) : X.size≤Y.size := R.nat_le.mpr (length_le sub)
theorem large (X : Part n) : 1≤X.size := by
  have h := R.nat_le.mpr (show 1≤X.xs.length from X.pos)
  rw [Semiring.natCast_one] at h
  exact h
theorem sp (X : Part n) : 0<X.size := R.natP X.pos
theorem sn (X : Part n) : X.size≠0 := Ne.symm (ne_of_lt X.sp)
theorem s0 (X : Part n) : 0≤X.size := le_of_lt X.sp
theorem wp (X : Part n) : 0<X.wt := R.invP X.sp
theorem w0 (X : Part n) : 0≤X.wt := le_of_lt X.wp
theorem sw (X : Part n) : X.size*X.wt=1 := Field.mul_inv_cancel X.sn
theorem ws (X : Part n) : X.wt*X.size=1 := Field.inv_mul_cancel X.sn

theorem mem_mu (h : x ∈ X) : X.mu x=X.wt := ite_eq_left h
theorem out_mu (h : x ∉ X) : X.mu x=0 := ite_eq_right h
theorem mu_le (X : Part n) (x : G n) : X.mu x≤X.wt := by
  unfold mu
  split
  · exact le_refl _
  · exact w0 _
theorem mu0 (X : Part n) (x : G n) : 0≤X.mu x := by
  unfold mu
  split
  · exact w0 _
  · exact le_refl _

theorem sum_indicator {K : Type} [CommRing K] (X : Part n) (f : G n → K) :
    whole (fun x => if x ∈ X then f x else 0) = sm X.xs f := by
  unfold whole
  rw [← sm.filter]
  exact sm.reindex _ _ id id f (nodup_pick _ (List.nodup_finRange _)) X.nd
    (fun _ hx => ⟨(picked.mp hx).2,rfl⟩)
    (fun t ht => ⟨picked.mpr ⟨List.mem_finRange t,ht⟩,rfl⟩)

theorem count (X : Part n) : cnt (space n) (fun x => x ∈ X) = X.xs.length := by
  have h := X.sum_indicator (fun _ => (1:Real))
  unfold whole at h
  rw [sm.indicator,sm.const,Semiring.mul_one] at h
  exact Nat.le_antisymm (R.nat_le.mp (le_of_eq h)) (R.nat_le.mp (le_of_eq h.symm))

theorem sum_mu (X : Part n) : whole X.mu=1 := by
  have h := X.sum_indicator (fun _ => X.wt)
  rw [sm.const] at h
  exact h.trans X.sw

theorem integral (X : Part n) (f : G n → Real) :
    whole (fun x => X.mu x*f x)=X.avg f := by
  unfold avg
  rw [← X.sum_indicator f,← sm.mul]
  apply sm.eq
  intro i _
  by_cases h : i ∈ X
  · rw [mem_mu h,ite_eq_left h]
  · rw [out_mu h,ite_eq_right h,Semiring.mul_zero,Semiring.zero_mul]

theorem avg_mul (X : Part n) (z : Real) (f : G n → Real) :
    X.avg (fun i => z*f i)=z*X.avg f := by
  unfold avg;rw [sm.mul];grind only
theorem avg_add (X : Part n) (f g : G n → Real) :
    X.avg (fun i => f i+g i)=X.avg f+X.avg g := by
  unfold avg;rw [sm.add,Semiring.left_distrib]
theorem avg_sub (X : Part n) (f g : G n → Real) :
    X.avg (fun i => f i-g i)=X.avg f-X.avg g := by
  unfold avg;rw [sm.sub];grind only
theorem avg_const (X : Part n) (z : Real) : X.avg (fun _ => z)=z := by
  rw [avg,sm.const,← Semiring.mul_assoc]
  change X.wt*X.size*z=z
  rw [ws,Semiring.one_mul]
theorem avg_le (h : ∀ i ∈ X, f i≤g i) : X.avg f≤X.avg g :=
  R.mulL (sm.le h) X.w0
theorem avg_eq (h : ∀ i ∈ X, f i=g i) : X.avg f=X.avg g :=
  congrArg (X.wt*·) (sm.eq h)
theorem avg_hi {c : Real} (h : ∀ i ∈ X, f i≤c) : X.avg f≤c :=
  le_trans (avg_le (g := fun _ => c) h) (le_of_eq (avg_const X _))
theorem avg_lo {c : Real} (h : ∀ i ∈ X, c≤f i) : c≤X.avg f :=
  le_trans (le_of_eq (avg_const X _).symm) (avg_le (f := fun _ => c) h)
theorem mean (X : Part n) (f : G n → Real) : X.size*X.avg f=sm X.xs f := by
  rw [avg,← Semiring.mul_assoc,sw,Semiring.one_mul]
theorem peak {c : Real} (h : c≤X.avg f) : ∃ i ∈ X, c≤f i :=
  sm.pick_high X.pos (le_trans (R.mulL h X.s0) (le_of_eq (X.mean f)))
theorem avg_swap (X Y : Part n) (f : G n → G n → Real) :
    X.avg (fun x => Y.avg (f x))=Y.avg (fun y => X.avg (fun x => f x y)) := by
  unfold avg
  rw [sm.mul,sm.mul,sm.swap X.xs Y.xs f]
  grind only

end Part
end
end PathWeaverFormal.Roth
