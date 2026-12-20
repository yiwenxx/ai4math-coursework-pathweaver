import PathWeaverFormal.Ranked.Reservoir.Cubic
import PathWeaverFormal.Ranked.Reservoir.Padded

/-!
Power saving for fixed ranks. Use the same responses and live
window as in the previous reservoir bound, with shorter lists
of forbidden positions.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

variable {F : List α → List α} {P Q w H U : List α} {V D : List (List α)}

variable {m b g : Nat}

theorem padded_row (a : Instance U F D s L d z) (ps : 0<s) (pz : 0<z)
    (ls : (8*d+1)*L≤s) (rs : (8*d+1)*((2*d+2*d)*L+(2*d+4))+2*d*L≤z)
    (space : s+32*z*s≤U.length) (tests : 4*D.length≤2^d) :
    ∃ Z : List α, Z.Nodup ∧ Z.length=z ∧ ∀ w∈D, separate w Z →
      ∃ X : List α, X.Nodup ∧ X.length=s ∧ w⊆X ∧ separate X Z ∧ F X⊆Z := by
  obtain ⟨P,Q,V,p,q,ok⟩ := stabilize a (b:=8) (by decide) ls rs
  have nd : (trim P U).Nodup := nodup_pick _ a.nd
  have len := trim_room a.nd P
  have u := Nat.le_mul_of_pos_right (32*z) ps
  have rate : 16*(2*z)*s≤(trim P U).length := by rw [←Nat.mul_assoc]; change 32*z*s≤_;omega
  apply reserve_from ok.short ok.free D (U:=trim P U) (fun _ e => (trim_in.mp e).2) q
  apply batch_from ok.pos nd pz (by omega) D tests
  exact fun w hw fr => padded_decay ok nd rate (a.short w hw) fr (Nat.le_refl _)

def slots (d L : Nat) := 9*d*(L+1)
def buffer (d L : Nat) := 64*d^2*(L+1)

theorem quotas (pd : 0<d) :
    0<slots d L ∧ 0<buffer d L ∧ (8*d+1)*L≤slots d L ∧
    (8*d+1)*((2*d+2*d)*L+(2*d+4))+2*d*L≤buffer d L := by
  have u : d≤d^2 := by simpa using Nat.pow_le_pow_right pd (by decide : 1≤2)
  unfold slots buffer
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),Nat.mul_pos (by omega) (Nat.succ_pos _),
    Nat.mul_le_mul (by omega) (by omega),?_⟩
  have h : (2*d+2*d)*L+(2*d+4)≤6*d*(L+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul (by omega : 8*d+1≤9*d) h)
    (Nat.mul_le_mul_left (2*d) (Nat.le_succ L)))
  rw [←Nat.mul_assoc,←Nat.add_mul,show 9*d*(6*d)=54*d^2 by grind]
  exact Nat.mul_le_mul_right _ (by omega)

def limit (g L : Nat) := 18432*(L+1)^5*((3*g+1).log2+3)^3

theorem product_bound (g L : Nat) :
    32*buffer (rankCost g L) L*slots (rankCost g L) L=limit g L := by
  unfold slots buffer limit rankCost
  rw [show 18432=32*64*9 by decide, Nat.mul_pow]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem missed (F G : Input (3*g) → Fin L → Fin (3*g)) (h : limit g L≤g) :
    ∃ X Y : Input (3*g), count X=g ∧ count Y=2*g ∧ (∀ i, X i → Y i) ∧ missBoth F G X Y := by
  let d := rankCost g L
  let s := slots d L
  let z := buffer d L
  let n := g+s+z
  let b := 2*g+z
  let m := 3*g
  have pd : 0<d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨ps,pz,ls,rs⟩ := quotas (L:=L) pd
  change 0<s at ps
  have size : 32*z*s≤g := Nat.le_trans (Nat.le_of_eq (product_bound ..)) h
  have u := Nat.le_mul_of_pos_right (32*z) ps
  have v := Nat.le_mul_of_pos_left s (show 0<32*z by unfold z;omega)
  have small : n≤b := by unfold n b;omega
  have wide : b≤m := by unfold b m;omega
  obtain ⟨labels,tests⟩ := rates (Nat.le_trans small wide : n≤3*g) L
  let f (X : List (Fin n)) := response X (F (put m b X))
  have a : Instance (ind n) f (palette n L) s L d z := by
    refine ⟨fun _ => List.mem_finRange _,List.nodup_finRange _,by rw [ind_len];unfold n;omega,
      by rw [palette_size];exact labels,fun _ hv => palette_len hv,?_⟩
    intro X _ _
    exact ⟨responsive _ _,fun _ hi hv => (response_mem.mp hv).1 hi⟩
  obtain ⟨Z,nz,ez,r⟩ := padded_row a ps pz ls rs (by rw [ind_len];unfold n;omega)
    (by rw [palette_size];exact tests)
  let w := response Z (G (mask m b Z))
  obtain ⟨X,nx,ex,sub,sep,l⟩ := r w (responsive ..) (fun _ hv => (response_mem.mp hv).1)
  refine ⟨put m b X,mask m b Z,?_,?_,across F G sep l sub⟩
  · have := put_count small wide nx
    unfold n b m at *
    omega
  · have := mask_count small wide nz
    unfold b m at *
    omega

theorem polynomial (F G : Input (3*g) → Fin L → Fin (3*g))
    (ok : ∀ X Y, count X=g → count Y=2*g → (∀ i, X i → Y i) →
      (∃ i, Y (F X i) ∧ ¬X (F X i)) ∨ (∃ j, Y (G Y j) ∧ ¬X (G Y j))) :
    g < 18432*(L+1)^5*((3*g+1).log2+3)^3 := by
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨X,Y,a,b,c,left,right⟩ := missed F G big
  rcases ok X Y a b c with ⟨i,h,d⟩|⟨j,h,d⟩
  · exact d (left i h)
  · exact d (right j h)

#print axioms polynomial
end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
