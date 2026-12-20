import PathWeaverFormal.Ranked.Reservoir.Window

/-!
A power lower bound for selectors on two comparable Boolean layers.
The two functions may differ and are only tested on nested inputs.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {g : Nat}

def rankCost (g L : Nat) := (L+1)*((3*g+1).log2+3)
def leftSize (d L : Nat) := 5*d*(L+1)
def rightSize (d L : Nat) := 256*d^3*(L+1)

theorem costs (d L : Nat) (pos : 0<d) :
    Budget (leftSize d L) (2*d) L d (rightSize d L) := by
  have a : 1≤d^2 := Nat.pow_pos pos
  have u : d≤d^2 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤2)
  have v : d^2≤d^3 := Nat.pow_le_pow_right pos (by decide)
  refine ⟨by omega,Nat.mul_pos (by omega) (Nat.succ_pos _),
    Nat.mul_pos (by omega) (Nat.succ_pos _),Nat.le_refl _,?_,?_⟩
  · exact Nat.mul_le_mul (by omega) (by omega)
  · unfold leftSize rightSize
    have eq : (16*(2*d)*d+1)*(5*d*(L+1))+(4*d+1)*(2*d*(L+1))+2*d*(L+1) =
        (160*d^3+8*d^2+9*d)*(L+1) := by
      simp only [Nat.add_mul,Nat.one_mul,← Nat.mul_assoc,Nat.pow_succ, Nat.pow_zero]
      grind
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2*d) (Nat.le_succ L)) _)
    rw [eq]
    exact Nat.mul_le_mul_right _ (by omega)

theorem rates (h : n≤3*g) (L : Nat) :
    (n+1)^L*2^L≤2^rankCost g L ∧ 4*(n+1)^L≤2^rankCost g L := by
  have u : n+1≤2^((3*g+1).log2+1) :=
    Nat.le_trans (Nat.succ_le_succ h) (Nat.le_of_lt Nat.lt_log2_self)
  have a := Nat.pow_le_pow_left u L
  rw [←Nat.pow_mul] at a
  unfold rankCost
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul_right _ a)
    rw [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.succ_mul L,Nat.mul_comm L,Nat.add_mul,Nat.add_mul];omega
  · apply Nat.le_trans (Nat.mul_le_mul_left _ a)
    rw [show 4=2^2 by decide,←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.succ_mul L,Nat.mul_comm L,Nat.add_mul,Nat.add_mul];omega

theorem scale (h : 20480*(L+1)^6*((3*g+1).log2+3)^4≤g) :
    16*rightSize (rankCost g L) L*leftSize (rankCost g L) L≤g := by
  apply Nat.le_trans _ h
  unfold rightSize leftSize rankCost
  rw [show 20480=16*256*5 by decide,show (L+1)^6=(L+1)^3*(L+1)*(L+1)*(L+1) by
    simp only [←Nat.pow_succ],Nat.mul_pow,show ((3*g+1).log2+3)^4=
      ((3*g+1).log2+3)^3*((3*g+1).log2+3) from Nat.pow_succ _ _]
  exact Nat.le_of_eq (by ac_rfl)

theorem missed (F G : Input (3*g) → Fin L → Fin (3*g))
    (h : 20480*(L+1)^6*((3*g+1).log2+3)^4≤g) :
    ∃ X Y : Input (3*g), count X=g ∧ count Y=2*g ∧ (∀ i, X i → Y i) ∧ missBoth F G X Y := by
  let d := rankCost g L
  let s := leftSize d L
  let z := rightSize d L
  let n := g+s+z
  have pd : 0<d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have b : Budget s (2*d) L d z := costs d L pd
  have a : 16*z*s≤g := scale h
  have u := Nat.le_mul_of_pos_right (16*z) b.ps
  have v := Nat.le_mul_of_pos_left s (show 0<16*z by have := b.pz;omega)
  have m : n≤3*g := by unfold n;omega
  obtain ⟨x,y⟩ := rates m L
  obtain ⟨X,Y,c,e,t⟩ := obstruction_at F G b (n:=n) (b:=2*g+z)
    (by unfold n;omega) (by omega) (by unfold n;omega) (by unfold n;omega) x y
  exact ⟨X,Y,by unfold n at c;omega,by omega,t⟩

theorem polynomial (F G : Input (3*g) → Fin L → Fin (3*g))
    (ok : ∀ X Y, count X=g → count Y=2*g → (∀ i, X i → Y i) →
      (∃ i, Y (F X i) ∧ ¬X (F X i)) ∨ (∃ j, Y (G Y j) ∧ ¬X (G Y j))) :
    g < 20480*(L+1)^6*((3*g+1).log2+3)^4 := by
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨X,Y,a,b,c,left,right⟩ := missed F G big
  rcases ok X Y a b c with ⟨i,h,d⟩|⟨j,h,d⟩
  · exact d (left i h)
  · exact d (right j h)

#print axioms missed
#print axioms polynomial
end
end PathWeaverFormal.Ranked.Reservoir
