import PathWeaverFormal.Roth.Restart.Send
import PathWeaverFormal.Roth.Restart.Clear

/-! An absolute charge per unit of log-density gain. -/
namespace PathWeaverFormal.Roth.Restart
variable {b j i s t : Nat}

open Primitive

noncomputable def stopAt (b : Nat) :=
  Classical.choose (Roth.Record.last (fun i => 1024*(i*i)≤b) b)

theorem stop_le (b : Nat) : stopAt b≤b :=
  (Classical.choose_spec (Roth.Record.last _ _)).1

theorem stop_sq (b : Nat) : 1024*(stopAt b*stopAt b)≤b := by
  by_cases a : 0<stopAt b
  · exact (Classical.choose_spec (Roth.Record.last _ _)).2.1 a
  · rw [show stopAt b=0 by omega];omega

theorem stop_of {i : Nat} (h : 1024*(i*i)≤b) : i≤stopAt b := by
  have l : i≤i*i := by
    by_cases p : 0<i
    · exact Nat.le_mul_of_pos_right _ p
    · rw [show i=0 by omega];omega
  exact (Classical.choose_spec (Roth.Record.last (fun i => 1024*(i*i)≤b) b)).2.2 i (by omega) h

theorem stop_gt (b : Nat) : b<1024*((stopAt b+1)*(stopAt b+1)) := by
  apply Nat.lt_of_not_ge
  intro h
  have := stop_of h
  omega

theorem budget (b : Nat) : b≤2^(10+2*stopAt b) := by
  have h : stopAt b+1≤2^stopAt b := Nat.lt_two_pow_self
  apply Nat.le_trans (Nat.le_of_lt (stop_gt b))
  apply Nat.le_trans (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul h h))
  rw [← Nat.pow_add,show (1024:Nat)=2^10 by decide,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def charge (b : Nat) := 2^(380+192*b-12*stopAt b)

theorem scale_charge (b : Nat) : charge b * 2^(20+12*stopAt b) = unitCost*base b^6 := by
  simp only [charge,base,unitCost,← Nat.pow_mul,← Nat.pow_add]
  congr 1
  have := stop_le b
  omega

theorem old_charge (b : Nat) : charge b≤unitCost*base b^6 :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (Nat.le_of_eq (scale_charge b))

theorem split_bill (p : Index b j) (early : j≤stopAt b) :
    limit (Split.cost b j (Split.steps j)) 2 ≤ charge b := by
  have s := Nat.le_trans (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul early early)) (stop_sq b)
  have small : j≤j*j := by
    by_cases h : 0<j
    · exact Nat.le_mul_of_pos_right _ h
    · rw [show j=0 by omega];omega
  have a : (192*j+32)*(64*j+4)=12288*(j*j)+2816*j+128 := by grind only
  have h : 0<Split.cost b j (Split.steps j) := Nat.two_pow_pos _
  have u : limit (Split.cost b j (Split.steps j)) 2≤
      2^7*Split.cost b j (Split.steps j) := by
    change 8*2^2*(Split.cost b j (Split.steps j)+3)≤_
    omega
  apply Nat.le_trans u
  simp only [charge,Split.cost,Split.steps,← Nat.pow_add,a]
  have := stop_le b
  have := p.big
  exact Nat.pow_le_pow_right (by decide) (by omega)

def samplesCost (b j : Nat) := cost (ceiling b) j (width b j)

theorem samplesCost_bound (b j : Nat) : samplesCost b j+3≤2^(168+192*b+43*j) := by
  have lim : ceiling b+1≤2^45*base b^4 := by
    have := Nat.pow_pos (n:=4) (base_pos b)
    unfold ceiling;omega
  have h := Nat.mul_le_mul_right (Empirical.trialsAt j (width b j)) lim
  have eq : 2^45*base b^4*Empirical.trialsAt j (width b j)=2^(165+192*b+43*j) := by
    simp only [base,width,Empirical.trialsAt,Empirical.allowance,show 4096=2^12 by decide,
      ← Nat.pow_mul,← Nat.pow_add]
    congr 1;omega
  rw [eq] at h
  rw [show 168+192*b+43*j=3+(165+192*b+43*j) by omega,Nat.pow_add 2 3]
  have := Nat.two_pow_pos (165+192*b+43*j)
  unfold samplesCost cost;omega

theorem bill (fast : stopAt b≤j) :
    limit (samplesCost b j) (freq j) ≤ charge b*bonus j := by
  change 8*freq j^2*(samplesCost b j+3)≤_
  apply Nat.le_trans (Nat.mul_le_mul_left _ (samplesCost_bound b j))
  simp only [bits,cut,freq,charge,bonus,ht,show 8=2^3 by decide,
    ← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem temporary (p : Index b j) : charge b*bonus j≤base b^20 := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (old_charge b))
  simp only [bonus,unitCost,ht,base,← Nat.pow_add,← Nat.pow_mul]
  have := p.big;have := p.len
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem travel (p : 8≤b) : (b+1)*base b^12≤base b^20 := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=b)))
  simp only [base,← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem affordable : charge b*(65536*base b^2)*2^(20+12*stopAt b)=2^416*base b^8 := by
  rw [Nat.mul_right_comm,scale_charge]
  simp only [unitCost,show 65536=2^16 by decide,base,← Nat.pow_add,← Nat.pow_mul]
  congr 1;omega

theorem capacity (p : 8≤b) : 1+charge b*(65536*base b^2)≤base b^20 := by
  have u := Nat.le_mul_of_pos_right (charge b*(65536*base b^2)) (Nat.two_pow_pos (20+12*stopAt b))
  rw [affordable] at u
  have h : 2^416*base b^8<base b^20 := by
    simp only [base,← Nat.pow_add,← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  omega
end PathWeaverFormal.Roth.Restart
