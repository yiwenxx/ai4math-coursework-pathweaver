import PathWeaverFormal.Roth.Cluster.Joint

/-! Uniform sample and rank budgets for all resolutions of the joint energy record. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Primitive
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n b j l v d e D E C k : Nat} {Z : Nat → Nat}
def digits (b : Nat) := b.log2+1
def fineMesh (b : Nat) := 2+digits b
def first (b : Nat) := 2^(70+128*b)
def middleBudget (b : Nat) := 2^(88+128*b)
def lastBudget (b : Nat) := 2^(96+128*b)
def spaceFor (l j : Nat) := 2^(28+l+64*j)
def least (l : Nat) := 2^(10+l)
def widthCost (b j : Nat) := 2^(64+digits b+64*j)
def trials (b j : Nat) := 2^(68+digits b+64*j)
def payment (b j : Nat) := 1+(lastBudget b+1)*trials b j
def rate (b : Nat) := 2^(288+digits b+128*b)

theorem enough (b : Nat) : b<2^digits b := Nat.lt_log2_self

theorem digits_small (p : 8≤b) : digits b≤b := by
  have r := Nat.log2_self_le (by omega : b≠0)
  have := Nat.lt_two_pow_self (n:=b)
  have t : b.log2<b := Nat.lt_of_not_ge (fun a =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) a) r) this)
  unfold digits;omega

theorem digits_price (p : 8≤b) : 2^digits b≤2*b := by
  rw [digits,Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem mesh_le (hb : 8≤b) : fineMesh b≤b := by
  have u : b<2^(b-2) := by
    suffices ∀ x, x+8<2^(x+6) by simpa only [Nat.sub_add_cancel hb, show b-8+6=b-2 by omega] using this (b-8)
    intro x
    induction x with
    | zero => decide
    | succ x ih => rw [Nat.succ_add,Nat.pow_succ];omega
  have v := Nat.log2_self_le (by omega : b≠0)
  have : b.log2<b-2 := Nat.lt_of_not_ge fun no => Nat.not_le_of_lt u
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) no) v)
  unfold fineMesh digits;omega

theorem small_digits (b : Nat) : digits (digits b)≤digits b := by
  have h := Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _ : 0<digits b))
  have u := Nat.lt_two_pow_self (n:=digits b)
  exact Nat.lt_of_not_ge (fun no => Nat.not_le_of_lt u
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) no) h))

theorem monotone (i j : Nat) (h : i≤j) : digits i≤digits j := by
  by_cases z : i=0
  · unfold digits;rw [z];simp
  have g := Nat.le_trans (Nat.log2_self_le z) h
  exact Nat.succ_le_succ (Nat.le_of_not_gt fun no => Nat.not_le_of_lt (enough j)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) no) g))

theorem budget {N A S V : Nat} (pos : 0<A) (small : 4*E≤D)
    (cost : 4*(N*(S*V))≤D) (match' : 4*(k+1)≤A) :
    A*(N*(S*V))+(k+1)*(D+1) < A*(D+1-E) := by
  have x := Nat.mul_le_mul_left A small
  have y := Nat.mul_le_mul_left A cost
  have z := Nat.mul_le_mul_right (D+1) match'
  rw [Nat.mul_left_comm A 4] at x y
  rw [Nat.mul_assoc 4,Nat.mul_succ A] at z
  rw [Nat.mul_sub,Nat.mul_succ A]
  omega

def Stage (Z : Nat → Nat) (b l E D : Nat) :=
  ∃ d e v, Window Z E D (spaceFor l b) (least l) 8192 (widthCost b b) d e v

theorem high_stage (_hb : 8≤b) (inc : ∀ i j, i≤j → Z i≤Z j)
    (lim : Z (lastBudget b)≤ht b*orderK 0) :
    Stage Z b 0 (middleBudget b) (lastBudget b) := by
  have bound : Z (lastBudget b)<2^(23+64*b) := by
    apply Nat.lt_of_le_of_lt lim
    rw [ht,orderK,← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply window (A:=2^(10+digits b)) inc bound (Nat.le_refl _)
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by decide) (Nat.two_pow_pos _)
  · simp only [widthCost,show 8192=2^13 by decide,show 128=2^7 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply budget (Nat.two_pow_pos _)
  · rw [middleBudget,lastBudget,show 4=2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [lastBudget,show 4=2^2 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have := enough b
    rw [Nat.pow_add]
    omega

theorem resize (h : Window Z E D (spaceFor l b) (least l) 8192 (widthCost b b) d e v)
    (le : j≤b) : ∃ w, Window Z E D (spaceFor l j) (least l) 8192 (widthCost b j) d e w := by
  let z := 2^(64*(b-j))
  have a : z*spaceFor l j=spaceFor l b := by
    unfold z spaceFor
    rw [← Nat.pow_add];congr 1;omega
  have c : z*widthCost b j=widthCost b b := by
    unfold z widthCost
    rw [← Nat.pow_add];congr 1;omega
  refine ⟨v*z,h.start,h.cap,Nat.le_trans h.high (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)),
    ?_,h.stable,?_⟩
  · rw [Nat.mul_comm v,Nat.mul_left_comm,← Nat.mul_assoc z,a]
    exact h.wide
  · intro t pt
    rw [Nat.mul_assoc v,c]
    exact h.slope t pt

theorem room (wide : d+spaceFor l j*v≤e) (high : least l≤v) :
    d+fee (ht j) l+(10+l)+(ht j*upperOrder l (2*v)+2)≤e := by
  have hv : 1024*2^l≤v := by rw [least,Nat.pow_add] at high;exact high
  have := Nat.lt_two_pow_self (n:=l)
  have h := ht_pos j;have k := orderK_pos l
  have a := Nat.le_mul_of_pos_left (orderK l) h
  have g := Nat.le_mul_of_pos_right (ht j) k
  have capV := Nat.le_mul_of_pos_left v (Nat.mul_pos h k)
  have t := Nat.le_mul_of_pos_right (ht j*orderK l) (by omega : 0<v)
  have eq : spaceFor l j=64*(ht j*orderK l) := by
    simp only [ht,spaceFor,orderK,show 64=2^6 by decide,← Nat.pow_add];congr 1;omega
  rw [eq,Nat.mul_assoc 64] at wide
  rw [fee,upperOrder,Nat.mul_add,Nat.mul_one,
    show ht j*(2*v*orderK l)=2*(ht j*orderK l*v) by ac_rfl]
  omega

theorem count (b j : Nat) (high : least l≤v) :
    0<v ∧ 8*2^(10+l)≤2^(2*v) ∧
    16*widthCost b j≤trials b j ∧ 4≤v ∧ 0<v*widthCost b j ∧ 4*2^(10+l)≤2^(v*widthCost b j) := by
  have hv : 1024*2^l≤v := by rw [least,Nat.pow_add] at high;exact high
  have := Nat.lt_two_pow_self (n:=l)
  have w : 0<widthCost b j := Nat.two_pow_pos _
  have u := Nat.le_mul_of_pos_right v w
  refine ⟨by omega,?_,?_,by omega,by omega,?_⟩ <;>
    simp only [show 4=2^2 by decide,show 8=2^3 by decide,show 16=2^4 by decide,trials,← Nat.pow_add] <;>
    first | exact Nat.pow_le_pow_right (by decide) (by omega)
          | rw [widthCost,← Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bill (b j : Nat) : Primitive.limit (payment b j) 2≤rate b*bonus j := by
  have H : lastBudget b+1≤2^(97+128*b) := by
    rw [lastBudget,show 97+128*b=96+128*b+1 by omega,Nat.pow_succ]
    have := Nat.two_pow_pos (96+128*b)
    omega
  have g := Nat.mul_le_mul_right (trials b j) H
  have t : payment b j+3≤2^(168+digits b+128*b+64*j) := by
    rw [trials,← Nat.pow_add] at g
    rw [show 168+digits b+128*b+64*j=
      3+(97+128*b+(68+digits b+64*j)) by omega,Nat.pow_add 2 3]
    have := Nat.two_pow_pos (97+128*b+(68+digits b+64*j))
    unfold payment trials;omega
  change 32*(payment b j+3)≤_
  apply Nat.le_trans (Nat.mul_le_mul_left 32 t)
  simp only [rate,bonus,ht,show 32=2^5 by decide,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem modest (hb : 8≤b) : rate b≤charge b := by
  have := digits_small hb;have := stop_le b;have := small_digits b
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end PathWeaverFormal.Roth.Restart.Cluster
