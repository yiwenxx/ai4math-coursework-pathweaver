import PathWeaverFormal.Alternating.Palette

/-! Bit accounting for products, powers and the two directions of a layer. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Spread

variable {x y z i j k l a b t : Nat}

def alphabet (i : Nat) := 2^(2^i)
def Cost (x i : Nat) := x≤alphabet i
def ell (k : Nat) := k.log2+1
def blocks (t : Nat) := 2^(14+6*t)
def scales (k : Nat) := 2^(18*k+8)
def trials (k : Nat) := 2^(60*k+2)
def path (k : Nat) := 128*k
def radix (k : Nat) := 2^(2^(18*k))+1
def limit (k b : Nat) := 2^(2^(18*k)+1+(42*k-b)*(42*k))

theorem pow2 (h : i≤j) : 2^i≤2^j := Nat.pow_le_pow_right (by decide) h
theorem costLE (h : i≤j) : alphabet i≤alphabet j := pow2 (pow2 h)

theorem Cost.le (h : Cost x i) : x≤alphabet i := h
theorem Cost.up (h : Cost x i) (hij : i≤j) : Cost x j := Nat.le_trans h.le (costLE hij)
theorem Cost.lower (h : Cost x i) (l : y≤x) : Cost y i := Nat.le_trans l h.le
theorem Cost.mul (h : Cost x i) (g : Cost y j) : Cost (x*y) (max i j+1) := by
  apply Nat.le_trans (Nat.mul_le_mul (h.up (Nat.le_max_left i j)).le (g.up (Nat.le_max_right i j)).le)
  unfold alphabet
  rw [← Nat.pow_add,Nat.pow_succ,Nat.mul_two]
  exact Nat.le_refl _

theorem Cost.pow (h : Cost x i) (l : y≤2^j) : Cost (x^y) (i+j) := by
  apply Nat.le_trans (Nat.pow_le_pow_left h.le _)
  unfold alphabet
  rw [← Nat.pow_mul,Nat.pow_add]
  exact pow2 (Nat.mul_le_mul_left _ l)

theorem Cost.succ (h : Cost x i) : Cost (x+1) (i+1) := by
  have t : Cost 2 0 := Nat.le_refl _
  have p := h.mul t
  rw [Nat.max_zero] at p
  by_cases z : x=0
  · rw [z]
    exact Nat.two_pow_pos _
  · exact Nat.le_trans (by omega) p.le

theorem narrow (h : x≤2^j) : Cost (2^x) j := pow2 h
theorem scaled (k : Nat) : k≤2^ell k := Nat.le_of_lt Nat.lt_log2_self
theorem times {c d : Nat} (h : c≤2^d) (k : Nat) : c*k≤2^(d+ell k) := by
  rw [Nat.pow_add];exact Nat.mul_le_mul h (scaled k)
theorem addPow (hx : x≤2^i) (hy : y≤2^j) : x+y≤2^(max i j+1) := by
  have b := Nat.le_trans hx (pow2 (Nat.le_max_left i j))
  have c := Nat.le_trans hy (pow2 (Nat.le_max_right i j))
  rw [Nat.pow_succ];omega
theorem mulPow (hx : x≤2^i) (hy : y≤2^j) : x*y≤2^(i+j) := by
  rw [Nat.pow_add];exact Nat.mul_le_mul hx hy

theorem short_nat (_hk : 0<k) (h : x≤128*k) : x≤2^(7+ell k) :=
  Nat.le_trans h (times (by decide : 128≤2^7) k)

theorem blocks_cost (hk : 0<k) (ht : t≤7*k) : Cost (blocks t) (7+ell k) :=
  narrow (short_nat hk (by omega))
theorem trials_cost (hk : 0<k) : Cost (trials k) (7+ell k) :=
  narrow (short_nat hk (by omega))
theorem scales_cost (hk : 0<k) : Cost (scales k) (7+ell k) :=
  narrow (short_nat hk (by omega))
theorem tiny (h : x≤2^i) : Cost x i :=
  Nat.le_trans h (pow2 (Nat.le_of_lt Nat.lt_two_pow_self))

theorem ratio_cost : Cost (ratio concentration) 14 := by
  unfold ratio q
  rw [← Nat.pow_succ',← Nat.pow_succ']
  exact narrow (by decide)

set_option exponentiation.threshold 13000 in
theorem ratio_exp : ratio concentration≤2^12290 := by
  unfold ratio q
  rw [← Nat.pow_succ',← Nat.pow_succ']
  exact Nat.le_refl _

theorem exception_exp (hk : 0<k) (ha : a≤42*k) :
    exceptionCost a (ratio concentration) spreadFactor≤2^(2*a+12304+ell k) := by
  have m := mulPow (mulPow (mulPow (show 16≤2^4 by decide) ratio_exp)
    (short_nat hk (show a+3≤128*k by omega))) (Nat.le_refl (2^(2*a)))
  have l := mulPow (show spreadFactor≤2^41 by decide) (Nat.le_refl (2^(2*a)))
  exact Nat.le_trans (addPow m l) (pow2 (by omega))

theorem buckets_cost (a : Nat) :
    Cost (buckets concentration (2^a) spreadFactor) (a+72) := by
  have q0 : Cost (q concentration) 14 :=
    ratio_cost.lower (by unfold ratio;have := Nat.le_mul_of_pos_left (q concentration) (by decide : 0<2);omega)
  have e := mulPow (show 1+18*spreadFactor≤2^48 by decide) (Nat.le_refl (2^a))
  exact (q0.pow e).up (by omega)


theorem dimension_cost (hk : 0<k) (hb : b≤42*k) : Cost (2^b) (7+ell k) :=
  narrow (short_nat hk (by omega))

theorem edge_cost (hk : 0<k) (hb : b≤42*k) (ha : a≤42*k) :
    Cost (edgeCost (2^b) (scales k) a (ratio concentration) spreadFactor)
      (2*a+12328+2*ell k) := by
  have sc := (scales_cost hk).succ.succ.succ.succ
  have t := (dimension_cost hk hb).mul (sc.mul sc)
  exact (t.pow (exception_exp hk ha)).succ.up (by omega)

theorem expansion_cost (hk : 0<k) (hb : b≤42*k) (ha : a≤42*k) :
    Cost (enlargement (2^b) a (ratio concentration) spreadFactor)
      (2*a+12380+2*ell k) := by
  have c0 : Cost (2*(spreadFactor+2)+1) 43 := tiny (by decide)
  have c := ((dimension_cost hk hb).mul c0).pow (exception_exp hk ha)
  have e := addPow (exception_exp hk ha)
    (mulPow (show 2≤2^1 by decide) (Nat.le_refl (2^(2*a))))
  have h := (tiny (by decide : 2≤2^1)).mul (ratio_cost.pow e)
  exact (h.mul c).up (by omega)

theorem heads (hk : 0<k) (t : Nat) :
    Cost (4^blocks t*trials k) (6*t+20+ell k) := by
  have h := (tiny (by decide : 4≤2^2)).pow (Nat.le_refl (2^(14+6*t)))
  exact (h.mul (trials_cost hk)).up (by omega)

theorem forward_price (hk : 0<k) (t a : Nat) :
    Cost (forwardMain (blocks t) (2^a) (trials k) (scales k))
      (18*k+6*t+a+120+ell k) := by
  have r := (tiny (by decide : 8≤2^3)).mul (buckets_cost a)
  have body := r.pow (Nat.le_refl (2^(14+6*t)))
  exact (((heads hk t).mul body).pow (Nat.le_refl (2^(18*k+8)))).up (by omega)

theorem reverse_price (hk : 0<k) (hb : b≤42*k) (ha : a≤42*k) (t : Nat) :
    Cost (reverseMain (blocks t) (2^b) a (trials k) (scales k))
      (18*k+6*t+2*a+12420+2*ell k) := by
  have r := ((tiny (by decide : 8≤2^3)).mul (expansion_cost hk hb ha)).mul (edge_cost hk hb ha)
  have body := r.pow (Nat.le_refl (2^(14+6*t)))
  exact (((heads hk t).mul body).pow (Nat.le_refl (2^(18*k+8)))).up (by omega)

theorem selected_price (hk : 0<k) (ht : t≤7*k) (h : Cost x i) :
    Cost (selected (blocks t) (path k) x) (i+30+2*ell k) := by
  have w : concentration*path k≤2^(18+ell k) := by
    unfold path;rw [← Nat.mul_assoc];exact times (by decide) k
  exact (((blocks_cost hk ht).mul h).pow w).up (by omega)

end PathWeaverFormal.Alternating
