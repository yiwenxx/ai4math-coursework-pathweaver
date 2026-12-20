import PathWeaverFormal.Roth.EnergyRecord
import PathWeaverFormal.RothEnvelope

/-!
The envelope is evaluated simultaneously on a chain of nested sets.
Bounded integer records give an adjacent pair on which *all* the relevant
entries are unchanged, so there is no radius error to pay at this stage.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical Shell Record
noncomputable section
variable {q n i j b h : Nat} {A B W V U : Part n}

theorem flat_step (g : Nat → Nat) {a m : Nat}
    (few : g m < g 0+m*a) : ∃ i, i<m ∧ g (i+1)<g i+a := by
  apply Classical.byContradiction
  intro no
  have h (i : Nat) (l : i≤m) : g 0 + i*a ≤ g i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have e : ¬g (i+1)<g i+a := fun t => no ⟨i,by omega,t⟩
      rw [Nat.succ_mul]
      omega
  have := h m (by omega)
  omega

theorem simultaneous {k d m : Nat} (F : Nat → Nat → Nat)
    (up : ∀ j, j<m → ∀ i, i<k → F j i≤F (j+1) i)
    (cap : ∀ i, F m i≤d) (time : k*d<m) :
    ∃ j, j<m ∧ ∀ i, i<k → F (j+1) i=F j i := by
  let g (j : Nat) := total (List.range k) (F j)
  have h : g m ≤ k*d := by
    have t := total_mono (List.range k) cap
    rw [total_const,List.length_range] at t
    exact t
  obtain ⟨j,l,e⟩ := flat_step g (m := m) (a := 1) (by omega)
  refine ⟨j,l,fun i u => ?_⟩
  let delta (x : Nat) := F (j+1) x - F j x
  have le : total (List.range k) (F j)+ total (List.range k) delta ≤ g (j+1) := by
    rw [← total_add]
    apply Empirical.sum_on
    intro a ha
    have := up j l a (List.mem_range.mp ha)
    unfold delta
    omega
  have one := single_le (List.mem_range.mpr u) delta
  have := up j l i u
  change g j+total (List.range k) delta ≤ _ at le
  unfold delta at *
  omega

def stride (q : Nat) := 1024*q^3
def width (q : Nat) := 65536*stride q
def allowance (q : Nat) := 2^14*q^4
def band (A B W V : Part n) (q i : Nat) :=
  value A B W V (q^2) (64*q) (i*stride q)

theorem plateau (pq : 65536≤q) (size : Loss B A (q^2))
    (W : Part n) (V : Nat → Part n) (up : ∀ j, j<q^6 → V j ⊆ V (j+1)) :
    ∃ j, j<q^6 ∧ ∀ i, i≤10*q → band A B W (V (j+1)) q i=band A B W (V j) q i := by
  have room : (10*q+1)*(q^2*(64*q))<q^6 := by
    have le := Nat.mul_le_mul_right (q^2*(64*q)) (by omega : 10*q+1≤11*q)
    have eq : 11*q*(q^2*(64*q))=704*q^4 := by grind only
    have big : 704<q^2 := Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) q)
    rw [show q^6=q^2*q^4 by rw [← Nat.pow_add]]
    exact Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.le_of_eq eq))
      (Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (by omega)))
  obtain ⟨j,l,h⟩ := simultaneous (fun j => band A B W (V j) q)
    (fun j hj _ _ => monotone size (up _ hj) (Nat.le_refl _)) (fun _ => bound _ _ _ _ _ _ _) room
  exact ⟨j,l,fun i hi => h i (by omega)⟩

def Stable (z : Nat → Nat) (q h i : Nat) :=
  z (i+1)<z i+64*q*h ∧
    ∀ j s, 0<j → s+65536*j=i+1 → z (i+1)+z s+64*(2*j+102) ≤ 2*z i

theorem choose_band (z : Nat → Nat) (hb : 1≤b) (eq : q=2^(8*b)) (high : 16*q≤z q) :
    (∃ i, i≤10*q ∧ 64*q*(q*b)≤z i) ∨
    (∃ i, i<10*q ∧ 8*q≤z i ∧ Stable z q 1 i) ∨
    (∃ i, i<10*q ∧ 64*q*q≤z i ∧ Stable z q b i) := by
  let t (i : Nat) := 64*q+z i
  have convert (i h) (s : RothEnvelope.stable t q h i) : Stable z q h i := by
    unfold RothEnvelope.stable t at s
    obtain ⟨a,g⟩ := s
    have trim (A B C D E : Nat) (w : A+B+(A+C)+D≤2*(A+E)) : B+C+D≤2*E :=
      by omega
    exact ⟨by omega,fun j k p r => trim _ _ _ _ _ (g j k p r)⟩
  rcases RothEnvelope.at_parameter (z := t) hb eq (by unfold t;omega) with
    ⟨i,l,h⟩|⟨i,l,h,s⟩|⟨i,l,h,s⟩
  · unfold t at h;rw [Nat.mul_add,Nat.mul_one] at h
    exact Or.inl ⟨i,l,by omega⟩
  · unfold t at h
    exact Or.inr (Or.inl ⟨i,l,by omega,convert i 1 s⟩)
  · unfold t at h;rw [Nat.mul_add,Nat.mul_one] at h
    exact Or.inr (Or.inr ⟨i,l,by omega,convert i b s⟩)

variable [NeZero n]
theorem band_start (pq : 65536≤q) (size : Loss B A (q^2)) (wv : W ⊆ V)
    (high : (5/4:Real)^High.exponent (q^2) ≤ moment A B W W (High.exponent (q^2))) :
    16*q≤band A B W V q q := by
  have p : 1≤q^2 := Nat.pow_pos (by omega)
  obtain ⟨X,⟨sub,h⟩,e⟩ := start_energy p size high
  have room : q^2*High.exponent (q^2)+2≤q*stride q := by
    have l : 0<q^4 := Nat.pow_pos (by omega)
    unfold High.exponent stride
    have eq : q^2*(2*(8*q^2))=16*q^4 := by grind only
    have f : q*(1024*q^3)=1024*q^4 := by grind only
    omega
  apply witness_le size
  refine ⟨X,Part.trans sub wv,Loss.more h room,?_⟩
  rw [show 64*q=4*(16*q) by omega,pow_mul]
  exact R.pow_le (by grind only) e _

#print axioms plateau
#print axioms band_start
end
end PathWeaverFormal.Roth
