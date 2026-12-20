import PathWeaverFormal.FractionalConflict
import PathWeaverFormal.RothEnvelope

/-!
Integer accounting for the four density increment cases. The analytic
input to the last theorem is proved in Roth/Embed.lean.
-/
namespace PathWeaverFormal.RothBudget
open Jsp158 FractionalConflict FiniteTables
variable {C b q N M : Nat}

inductive Phase where
  | low | largeSpectrum | intermediate | final

def gain (b q : Nat) : Phase → Nat
  | .low => 1
  | .largeSpectrum => b
  | .intermediate => q
  | .final => q*b

def rank (b q : Nat) : Phase → Nat
  | .low => q^6
  | .largeSpectrum => q^7
  | .intermediate => q^7*2^(2*b)
  | .final => q^8

private theorem cheap (eq : q=2^(8*b)) (x : Phase) :
    b*rank b q x ≤ q^7*gain b q x := by
  have bh : b≤2^b := Nat.le_of_lt Nat.lt_two_pow_self
  have small : b≤q := Nat.le_trans bh (eq ▸ Nat.pow_le_pow_right (by decide) (by omega))
  cases x with
  | low =>
    simp only [rank,gain,Nat.mul_one,Nat.pow_succ q 6]
    rw [Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ small
  | largeSpectrum => simp [gain,rank,Nat.mul_comm]
  | intermediate =>
    have le : b*2^(2*b)≤q := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ bh)
      rw [← Nat.pow_add,eq]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [rank,gain,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ le
  | final =>
    rw [gain,rank,Nat.pow_succ q 7]
    exact Nat.le_of_eq (by ac_rfl)

theorem costs (pos : 1≤b) (eq : q=2^(8*b)) (xs : List Phase) :
    b*(xs.map (rank b q)).sum ≤ q^7*(xs.map (gain b q)).sum ∧
    xs.length ≤ (xs.map (gain b q)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons]
    refine ⟨Nat.add_le_add (cheap eq x) ih.1,?_⟩
    have p : 0<q := eq ▸ Nat.two_pow_pos _
    have a : 1≤gain b q x := by
      cases x <;> simp only [gain] <;> first | omega | exact Nat.mul_pos p pos
    omega

/-- Number of frequencies, log inverse radius and the terminal volume
    comparison are kept separate. C absorbs the fixed constants. -/
def Iteration (M b q C : Nat) :=
  ∃ (xs : List Phase) (d u : Nat),
    (xs.map (gain b q)).sum ≤ C*q^2 ∧
    d ≤ 1+C*(xs.map (rank b q)).sum ∧
    u ≤ C*b*(xs.length+1) ∧
    M ≤ 2^(C*q^2+d*u)

def coefficient (C : Nat) := C+(1+C*C)*(C*(C+1))

theorem terminal (pos : 1≤b) (eq : q=2^(8*b)) (cert : Iteration M b q C) :
    M ≤ 2^(coefficient C*q^11) := by
  obtain ⟨xs,d,u,g,r,s,h⟩ := cert
  obtain ⟨price,len⟩ := costs pos eq xs
  have pq : 0<q := eq ▸ Nat.two_pow_pos _
  have bq : b≤q := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (show 2^b≤q by rw [eq];exact Nat.pow_le_pow_right (by decide) (by omega))
  have ub : xs.length+1 ≤ (C+1)*q^2 := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.le_trans len g) (Nat.pow_pos pq)
  have db : b*d ≤ (1+C*C)*q^9 := by
    apply Nat.le_trans (Nat.mul_le_mul_left b r)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm b C,Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add
    · exact Nat.le_trans bq (by simpa using Nat.pow_le_pow_right pq (by decide : 1≤9))
    · have le := Nat.le_trans price (Nat.mul_le_mul_left (q^7) g)
      apply Nat.le_trans (Nat.mul_le_mul_left C le)
      exact Nat.le_of_eq (by rw [show q^9=q^7*q^2 from Nat.pow_add q 7 2];ac_rfl)
  apply Nat.le_trans h
  apply Nat.pow_le_pow_right (by decide)
  rw [coefficient,Nat.add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pq (by decide)))
  calc
    d*u ≤ d*(C*b*((C+1)*q^2)) := Nat.mul_le_mul_left _ (Nat.le_trans s (Nat.mul_le_mul_left _ ub))
    _ = b*d*(C*(C+1)*q^2) := by ac_rfl
    _ ≤ ((1+C*C)*q^9)*(C*(C+1)*q^2) := Nat.mul_le_mul_right _ db
    _ = _ := by rw [show q^11=q^9*q^2 from Nat.pow_add q 9 2];ac_rfl

/-- The analytic input, stated for arbitrary 3-AP-free sets.
    It gives a trace with four separate integer inequalities. -/
def DensityIteration (C : Nat) :=
  ∀ (M : Nat) (A : Nat → Prop) (b q : Nat),
    0<M → ThreeFree M A → 8≤b → q=2^(8*b) →
    12*M ≤ 2^(q^2)*cnt (List.range M) A →
    Iteration M b q C

theorem bracket (x : Nat) (p : 1≤x) :
    ∃ b q : Nat, 8≤b ∧ q=2^(8*b) ∧ x≤q^2 ∧ q^2≤2^128*x := by
  let b := max 8 (x.log2/16+1)
  refine ⟨b,2^(8*b),Nat.le_max_left _ _,rfl,?_,?_⟩
  · rw [← Nat.pow_mul]
    apply Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := x)))
    exact Nat.pow_le_pow_right (by decide) (by unfold b;omega)
  · rw [← Nat.pow_mul]
    have le := Nat.mul_le_mul_left (2^128) (Nat.log2_self_le (by omega : x≠0))
    rw [← Nat.pow_add] at le
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold b;omega)) le

theorem consequence (iteration : DensityIteration C) (pos : 0<N) :
    N.log2^2 ≤ (coefficient C+1)^2*(2^128)^11*((h N).log2+5)^11 := by
  let M := prefixLength N
  have pm : 0<M := by unfold M prefixLength;omega
  have le : M ≤ h N*r3 M := lower N
  obtain ⟨A,free,eq⟩ := (r3_spec M).1
  obtain ⟨b,q,hb,pq,size,small⟩ := bracket ((h N).log2+5) (by omega)
  have start : 12*M ≤ 2^(q^2)*cnt (List.range M) A := by
    rw [eq]
    have up : 16*h N ≤ 2^(q^2) := by
      apply Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.le_of_lt Nat.lt_log2_self))
      rw [show (16:Nat)=2^4 by decide,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ up)
    rw [Nat.mul_assoc]
    omega
  have top := terminal (by omega) pq (iteration M A b q pm free hb pq start)
  have mp : N≤M*2 := by unfold M prefixLength;omega
  have num : N≤2^(coefficient C*q^11+1) := by
    rw [Nat.pow_succ]
    exact Nat.le_trans mp (Nat.mul_le_mul_right 2 top)
  have pow : 0<q^11 := Nat.pow_pos (pq ▸ Nat.two_pow_pos _)
  have log : N.log2 ≤ (coefficient C+1)*q^11 := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.le_of_not_gt fun h => Nat.not_le_of_lt
      (Nat.pow_lt_pow_right (by decide : 1<2) (show coefficient C*q^11+1<N.log2 by omega))
      (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt pos)) num)
  apply Nat.le_trans (Nat.pow_le_pow_left log 2)
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 11 2,Nat.pow_mul,Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)

#print axioms terminal
#print axioms consequence
end PathWeaverFormal.RothBudget
