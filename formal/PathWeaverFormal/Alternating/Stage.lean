import PathWeaverFormal.Alternating.Caps

/-! Logarithmic cost recurrences. A heavy step pays for every descendant on just one side. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette

variable {k b c t x y z w a : Nat}
def Stage (k b x y : Nat) := Palette (2^b) (limit k b) (trials k) (alphabet x) (alphabet y)

theorem left_step (hk : 0<k) (hb : b≤42*k) (hc : 17≤c)
    (len : 6*t+c=b) (ht : ell k≤t) (side : c=2*a)
    (next : Stage k c x y)
    (main : 18*k+6*t+a+121+ell k≤z) (many : x+15+6*t≤z)
    (few : y+30+2*ell k≤w) : Stage k b z w := by
  have := ell_pos k
  have r := step_valid hk hb hc len ht
  have sub : Palette (2^c) (2^b*limit k b) (trials k) (alphabet x) (alphabet y) :=
    Palette.relax next (limit_step hb (by omega)) (Nat.le_refl _) (Nat.le_refl _)
  have size : 2^c≤(2^a)^2 := by rw [← Nat.pow_mul,Nat.mul_comm a,side];exact Nat.le_refl _
  refine Palette.relax (forward r (Nat.two_pow_pos _) size sub) (Nat.le_refl _) ?_ ?_
  · have p : Cost (alphabet x) x := Nat.le_refl _
    exact (((forward_price hk t a).mul (p.pow (Nat.le_refl (2^(14+6*t))))).up (by omega)).le
  · have p : Cost (alphabet y) y := Nat.le_refl _
    exact ((selected_price hk (show t≤7*k by omega) p).up few).le

theorem right_step (hk : 0<k) (hb : b≤42*k) (hc : 17≤c)
    (len : 6*t+c=b) (ht : ell k≤t) (side : c=3*a)
    (next : Stage k c x y)
    (few : x+30+2*ell k≤z)
    (main : 18*k+6*t+2*a+12421+2*ell k≤w) (many : y+15+6*t≤w) : Stage k b z w := by
  have := ell_pos k
  have r := step_valid hk hb hc len ht
  have sub : Palette (2^c) (2^b*limit k b) (trials k) (alphabet x) (alphabet y) :=
    Palette.relax next (limit_step hb (by omega)) (Nat.le_refl _) (Nat.le_refl _)
  refine Palette.relax (backward r (pow2 (Nat.le_of_eq side)) sub) (Nat.le_refl _) ?_ ?_
  · have p : Cost (alphabet x) x := Nat.le_refl _
    exact ((selected_price hk (show t≤7*k by omega) p).up few).le
  · have p : Cost (alphabet y) y := Nat.le_refl _
    have u := reverse_price hk (show c≤42*k by omega) (show a≤42*k by omega) t
    exact ((u.mul (p.pow (Nat.le_refl (2^(14+6*t))))).up (by omega)).le

theorem final_stage (hk : 0<k) (hx : 0≤x) (hy : 30*k+4≤y) : Stage k (12*k) x y := by
  have p := (tiny (by decide : 2≤2^1)).mul (limit_cost hk (12*k))
  refine Palette.relax (leaf _ _ _) (Nat.le_refl _) ?_ ?_
  · exact Nat.le_trans (Nat.two_pow_pos _) (costLE hx)
  · exact ((p.succ.pow (Nat.le_refl (2^(12*k)))).up (by omega)).le

end PathWeaverFormal.Alternating
