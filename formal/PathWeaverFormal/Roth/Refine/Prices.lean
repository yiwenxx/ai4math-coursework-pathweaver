import PathWeaverFormal.Roth.Refine.Pool

/-! A uniform loss per round of sampling despite the growing sample size. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster Primitive
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b l j p v m u A E C D d k : Nat} {Y U V T Z W : Part n}
    {P : G n → G n → Prop}

def accuracy (l j : Nat) := if l=0 then 10 else 66+l+64*j
def unitCost (b j : Nat) := 2^(180+128*b+64*j)
def payment (b j : Nat) := 2^(184+digits (digits b)+128*b+64*j)
def rate (b : Nat) := 2^(288+digits (digits b)+128*b)

theorem sample_eq (l j p : Nat) : sample l j p=2^(64+(l-p)+64*j) := by
  rw [sample,weight,show 16=2^4 by decide,← Nat.pow_add];congr 1;omega

theorem lower_acc (l j : Nat) : least l≤2^accuracy l j := by
  apply Nat.pow_le_pow_right (by decide)
  unfold accuracy
  split <;> omega

theorem for_pool (h : 0<l) : 4*sample l j p≤2^accuracy l j := by
  rw [sample_eq,show 4=2^2 by decide,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold accuracy;split <;> omega

theorem moderate (hl : l=0 ∨ l=fineMesh b) (hj : j≤b) (hv : reserved l≤v) :
    accuracy l j+3≤v := by
  apply Nat.le_trans _ hv
  unfold accuracy reserved
  split
  · decide
  · have t := Cluster.enough b
    have s := Nat.lt_two_pow_self (n:=l)
    have e : l=2+digits b := by unfold fineMesh at hl;omega
    have g : 2^l=4*2^digits b := by rw [e,Nat.pow_add]
    rw [Nat.pow_add]
    omega

theorem samples_pay (hv : accuracy l j+3≤v) (p : Nat) :
    0<sample l j p ∧ 4≤band v p ∧ 0<weight l j p ∧
    8*2^accuracy l j≤2^(2*v) ∧ 4*2^accuracy l j≤2^(band v p*weight l j p) := by
  have h := Nat.le_mul_of_pos_left v (Nat.mul_pos (Nat.two_pow_pos p) (Nat.two_pow_pos p))
  have u : 0<weight l j p := Nat.two_pow_pos _
  have a : 10≤accuracy l j := by unfold accuracy;split <;> omega
  have s := Nat.le_trans h (Nat.le_mul_of_pos_right _ u)
  refine ⟨by rw [sample_eq];exact Nat.two_pow_pos _,by unfold band;omega,u,?_,?_⟩
  · rw [show 8=2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 4=2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold band;omega)

theorem first_cost (le : D≤lastBudget b) : 2+(D+1)*sample l j l≤unitCost b j := by
  have cap : D+1≤2^(97+128*b) := by
    rw [show 97+128*b=96+128*b+1 by omega,Nat.pow_succ]
    unfold lastBudget at le;have := Nat.two_pow_pos (96+128*b);omega
  have a := Nat.mul_le_mul_right (sample l j l) cap
  rw [sample_eq,← Nat.pow_add] at a
  rw [sample_eq,unitCost,show 180+128*b+64*j=2+(178+128*b+64*j) by omega,Nat.pow_add 2 2]
  have h := Nat.le_trans a (Nat.pow_le_pow_right (by decide)
    (show 97+128*b+(64+(l-l)+64*j)≤178+128*b+64*j by omega))
  have := Nat.two_pow_pos (178+128*b+64*j)
  omega

theorem more_cost (pv : 0<v) (cut : p+1≤l) (le : D≤lastBudget b)
    (pay : Joint.floor l*(spaceFor l j*v)≤D) :
    2+(band v (p+1)*weight l j (p+1)+1)*sample l j p≤unitCost b j := by
  have t := layer_eq (t:=1) (v:=v) (j:=j) cut
  rw [Nat.one_mul,Nat.one_mul] at t
  have eq : band v (p+1)*weight l j (p+1)*sample l j p=
      2^(78+64*j)*(Joint.floor l*(spaceFor l j*v)) := by
    rw [t,Nat.mul_right_comm,← Nat.mul_assoc (2^(78+64*j)),sample_eq]
    simp only [Joint.floor,show 4294967296=2^32 by decide,← Nat.pow_add]
    rw [show 32+(p+1)+(64+(l-p)+64*j)=78+64*j+(19+l) by omega]
  have a := Nat.mul_le_mul_left (2^(78+64*j)) (Nat.le_trans pay le)
  rw [lastBudget,← Nat.pow_add] at a
  have g := Nat.le_mul_of_pos_left (sample l j p) (show 0<band v (p+1)*weight l j (p+1) from
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
        pv) (Nat.two_pow_pos _))
  rw [eq] at g
  rw [Nat.succ_mul,eq,unitCost,
    show 180+128*b+64*j=6+(78+64*j+(96+128*b)) by omega,Nat.pow_add 2 6]
  have := Nat.two_pow_pos (78+64*j+(96+128*b))
  omega

theorem payment_le (hl : l≤fineMesh b) :
    (l+1)*unitCost b j ≤ payment b j := by
  have t := Cluster.enough (digits b)
  have e : l+1≤2^(4+digits (digits b)) := by
    rw [Nat.pow_add]
    unfold fineMesh at hl;omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ e)
  rw [unitCost,← Nat.pow_add,payment]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bill (b j : Nat) : Primitive.limit (payment b j) 2≤rate b*bonus j := by
  change 32*(payment b j+3)≤_
  have t : 0<payment b j := Nat.two_pow_pos _
  apply Nat.le_trans (by omega : 32*(payment b j+3)≤2^7*payment b j)
  simp only [payment,rate,bonus,ht,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem modest (hb : 8≤b) : rate b≤charge b := by
  apply Nat.le_trans _ (Cluster.modest hb)
  have := small_digits b
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end PathWeaverFormal.Roth.Restart.Refine
