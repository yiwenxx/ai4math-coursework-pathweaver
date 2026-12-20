import PathWeaverFormal.SelectorLower
import PathWeaverFormal.Ranked.Reservoir.Cubic

/-!
Variable ranks need no random completion. The estimate holds on
every ordered grid by restriction to the first two symbols.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {F : List α → List α} {P Q w H U : List α} {V : List (List α)}

variable {D : List (List α)} {J : Nat}
open BlockSelector

theorem unpadded (a : Instance U F D s L d z) (h : Budget s k L d z)
    (num : 4*D.length≤2^d) :
    ∃ Z : List α, Z.Nodup ∧ Z.length≤z ∧ ∀ w∈D, separate w Z →
      ∃ X : List α, X.Nodup ∧ X.length=s ∧ w⊆X ∧ separate X Z ∧ F X⊆Z := by
  apply Pairs.unpadded a h.left _ num
  have time := h.time
  have := h.pk
  apply Nat.le_trans _ h.right
  apply Nat.add_le_add _ (Nat.mul_le_mul_right L time)
  have bound : 2*d*L ≤ k*(L+1) := Nat.mul_le_mul time (Nat.le_succ _)
  have right : (4*d+1)*(2*d*L)≤(4*d+1)*(k*(L+1)) := Nat.mul_le_mul_left _ bound
  have left : (4*d+1)*(2*d*L) ≤ (16*k*d+1)*s := by
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h.left) (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.mul_le_mul_right d (show 2≤16*k by omega)) (Nat.le_succ _)))
  rw [show 4*d*L=2*d*L+2*d*L by grind,Nat.mul_add]
  exact Nat.add_le_add left right

theorem cubic_missed (F G : Input n → Fin L → Fin n)
    (h : 29*(L+1)^3*((3*n+1).log2+3)^2≤n) :
    ∃ X Y : Input n, count X+count (fun i => ¬Y i)≤29*(L+1)^3*((3*n+1).log2+3)^2 ∧
      (∀ i, X i → Y i) ∧ missBoth F G X Y := by
  let d := rankCost n L
  let s := leftSize d L
  let z := Pairs.size d L
  have pd : 0<d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have b := Pairs.budgets (L:=L) pd
  obtain ⟨x,y⟩ := rates (by omega : n≤3*n) L
  have u : s+z≤29*(L+1)^3*((3*n+1).log2+3)^2 := by
    have le : d≤d^2 := by simpa using Nat.pow_le_pow_right pd (by decide : 1≤2)
    apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (L+1)
      (Nat.mul_le_mul_left 5 le)) z)
    unfold z Pairs.size
    rw [←Nat.add_mul,←Nat.add_mul,show 5+24=29 by decide]
    unfold d rankCost
    rw [Nat.mul_pow,Nat.pow_succ (L+1) 2]
    exact Nat.le_of_eq (by ac_rfl)
  let f (X : List (Fin n)) := response X (F (put n n X))
  have a : Instance (ind n) f (palette n L) s L d z := by
    refine ⟨fun _ => List.mem_finRange _,List.nodup_finRange _,
      by rw [ind_len];exact Nat.le_trans u h,
      by rw [palette_size];exact x,fun _ hv => palette_len hv,?_⟩
    intro X _ _
    exact ⟨responsive _ _,fun _ hi hv => (response_mem.mp hv).1 hi⟩
  obtain ⟨Z,nz,ez,v⟩ := Pairs.unpadded a b.1 b.2 (by rw [palette_size];exact y)
  let w := response Z (G (mask n n Z))
  obtain ⟨X,nx,ex,sub,sep,l⟩ := v w (responsive ..) (fun _ hv => (response_mem.mp hv).1)
  refine ⟨put n n X,mask n n Z,?_,across F G sep l sub⟩
  have i := put_count (Nat.le_refl n) (Nat.le_refl n) nx
  have j := mask_count (Nat.le_refl n) (Nat.le_refl n) nz
  have e : count (fun i => ¬mask n n Z i)+count (mask n n Z)=n :=
    (cnt_neg ..).trans List.length_finRange
  omega

theorem relax_cubic (n L : Nat) :
    29*(L+1)^3*((3*n+1).log2+3)^2≤261*(L+1)^4*((3*n+1).log2+3)^3 :=
  Nat.mul_le_mul (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide))) (Nat.pow_le_pow_right (by omega) (by decide))

theorem variable_missed (F G : Input n → Fin L → Fin n)
    (h : 261*(L+1)^4*((3*n+1).log2+3)^3≤n) :
    ∃ X Y : Input n, count X+count (fun i => ¬Y i)≤261*(L+1)^4*((3*n+1).log2+3)^3 ∧
      (∀ i, X i → Y i) ∧ missBoth F G X Y := by
  obtain ⟨X,Y,c,u⟩ := cubic_missed F G (Nat.le_trans (relax_cubic ..) h)
  exact ⟨X,Y,Nat.le_trans c (relax_cubic ..),u⟩

def binary (hj : 2≤J) (X : Input n) (i : Fin n) : Fin J :=
  if X i then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem grid_cubic (hj : 2≤J) (T : (Fin n → Fin J) → Fin L → Fin n)
    (sel : Selects T r) : n ≤ r+29*(L+1)^3*((3*n+1).log2+3)^2 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨X,Y,len,sub,a,b⟩ := cubic_missed (T ∘ binary hj) (T ∘ binary hj) (by omega)
  have le (i) : (binary hj X i).val≤(binary hj Y i).val := by
    have := sub i
    unfold binary
    split <;> split <;>simp_all
  have eq (i) (e : Y i → X i) : binary hj X i=binary hj Y i := by
    simp [binary,show X i ↔ Y i from ⟨sub i,e⟩]
  have c := SelectorLower.count_of_covered (sel _ _ le (fun j => eq _ (a j)) (fun j => eq _ (b j)))
  have all : n≤count X+count (fun i => ¬Y i)+
      cnt (ind n) (fun i => binary hj X i≠binary hj Y i) := by
    refine Nat.le_trans ?_ (Nat.le_trans (cnt_or (ind n) (fun i => X i ∨ ¬Y i)
      (fun i => binary hj X i≠binary hj Y i)) (Nat.add_le_add_right (cnt_or ..) _))
    rw [cnt_yes _ ?_,ind_len]
    · exact Nat.le_refl _
    intro i _
    by_cases p : X i ∨ ¬Y i
    · exact Or.inl p
    have x : ¬X i := fun a => p (Or.inl a)
    have y : Y i := Classical.byContradiction (fun a => p (Or.inr a))
    exact Or.inr (by simp [binary,x,y,Fin.ext_iff])
  unfold ind at all
  omega

theorem grid (hj : 2≤J) (T : (Fin n → Fin J) → Fin L → Fin n)
    (sel : Selects T r) : n ≤ r+261*(L+1)^4*((3*n+1).log2+3)^3 := by
  exact Nat.le_trans (grid_cubic hj T sel) (Nat.add_le_add_left (relax_cubic n L) _)

#print axioms grid_cubic
#print axioms grid
end
end PathWeaverFormal.Ranked.Reservoir
