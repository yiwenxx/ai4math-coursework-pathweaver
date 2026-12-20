import PathWeaverFormal.Alternating.Checks.Chain

/-! Both alphabets have bit length at most a fixed polynomial in k times the dimension. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches Cascade

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

def overhead (k : Nat) := 140+9*ell k

theorem price (k : Nat) : Cost (colors k) (12*k+80+3*ell k) := Nat.le_refl _

theorem answer_price (k : Nat) : Cost (responses k) (12*k+100+5*ell k) := by
  have a := price k
  have b := a.pow (by decide : 2≤2^1)
  have c := a.pow (Nat.le_refl (2^(16+2*ell k)))
  exact (a.mul (b.mul (a.mul c))).up (by omega)

theorem size_term (hk : 4≤k) :
    Cost ((2*rangeAt k (6*k)+1)^lengthAt k (6*k)) (12*k+4) := by
  have a := fits hk (Nat.le_refl _)
  have h : chunk k (6*k)=2 := by rw [chunk,Nat.sub_self]
  rw [h] at a
  have top : Cost (base 2) 3 := by change 9≤256; decide
  have b := (top.pow (Nat.le_refl (2^(6*k)))).lower (show 2*rangeAt k (6*k)+1≤_ from a)
  exact (b.pow (Nat.le_refl (2^(12*k-6*k)))).up (by omega)

theorem outer_price (hk : 4≤k) :
    Cost (trials k*colors k^(6*k)) (12*k+overhead k) := by
  have a := (price k).pow (times (by decide : 6≤2^3) k)
  exact ((trials_cost (by omega)).mul a).up (by unfold overhead;omega)

theorem probe_price (hk : 4≤k) (h : w≤(2^(14*k))^(6*k)) :
    Cost (w*width k (6*k)) (10+2*ell k) := by
  rw [← Nat.pow_mul] at h
  have a := (narrow (mulPow (times (by decide : 14≤2^4) k) (times (by decide : 6≤2^3) k))).lower h
  have b := (narrow (short_nat (by omega : 0<k) (show 8*k≤128*k by omega))).lower
    (width_short hk (Nat.le_refl _))
  exact (a.mul b).up (by omega)

theorem inner_price (hk : 4≤k) (h : w≤(2^(14*k))^(6*k)) :
    Cost ((w*width k (6*k)*(responses k^(6*k)*
      (colors k*(2*rangeAt k (6*k)+1)^lengthAt k (6*k))))^(32*fanIn k*path k))
      (12*k+overhead k) := by
  have a := (answer_price k).pow (times (by decide : 6≤2^3) k)
  have b := (probe_price hk h).mul (a.mul ((price k).mul (size_term hk)))
  have e := mulPow (mulPow (by decide : 32≤2^5) (Nat.le_refl (2^(16+2*ell k))))
    (times (by decide : 128≤2^7) k)
  exact (b.pow e).up (by unfold overhead;omega)

theorem palette (hk : 4≤k) :
    Palette (dim k) (root k) (trials k) (alphabet (12*k+overhead k))
      (alphabet (12*k+overhead k)) := by
  intro β xs Z size bound
  obtain ⟨X,w,pw,le,_,b,ok⟩ := chain hk (Nat.le_refl _) bound
  have bundle := ok.close (Nat.two_pow_pos _) b
  have room : 2*(6*k*allowance k)≤2^precision k := by
    apply Nat.le_trans (mulPow (by decide : 2≤2^1) (mulPow (times
      (by decide : 6≤2^3) k) (Nat.le_refl _)))
    exact pow2 (by unfold precision;have := ell_le (k:=k) (by omega);omega)
  have many : 2*trials k≤2^path k := by
    rw [trials,← Nat.pow_succ'];exact pow2 (by unfold path;omega)
  have pos : 0<width k (6*k) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have final := bundle.pairing (Nat.two_pow_pos _) room (Nat.mul_pos pw pos)
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.two_pow_pos _) size many
  exact final.enlarge (outer_price hk).le (inner_price hk le).le

end
end Checks
end PathWeaverFormal.Alternating
