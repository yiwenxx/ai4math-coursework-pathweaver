import PathWeaverFormal.Alternating.Balanced.Layers

/-! A uniform bound for a complete run. -/
namespace PathWeaverFormal.Alternating.Balanced
open Classical FiniteTables Shell DigitPalette Routes Spread Batches Cascade Checks
noncomputable section
variable {β : Type} {k i w : Nat} {xs : List β} {M : Rel β}

def priceAt (k : Nat) := 12*k+140+5*ell k+2*ell (ell k)

def StageAt (xs : List β) (M : Rel β) (k i n m B : Nat) :=
  ∃ (X : β → Cloud m n) (w : Nat), 0<w ∧ w≤(2^(20*k))^i ∧
    Fits M X B ∧ (∀ x∈xs, Box B (X x)) ∧
    Reports xs M X (arityAt k) (outerSize k^i) (guardSize k) (replySize k^i) w
      (2^precision k) (i*slack k)

private theorem advance {n B : Nat} (hk : 4≤k) (hi : i+1≤depth k)
    (p : StageAt xs M k i (n*2) (blocksAt k i) B)
    (u : Sensor n (arityAt k*B) (blocksAt k i*2+extra k i) (outerSize k) (guardSize k)
      (2^precision k) (slack k)) :
    StageAt xs M k (i+1) n (blocksAt k i*2+extra k i) (arityAt k*B) := by
  obtain ⟨f,iso⟩ := sums hk hi
  obtain ⟨X,w,pw,wle,fit,bound,report⟩ := p
  have pj : 0<arityAt k := Nat.two_pow_pos _
  let Y (x : β) := expand f (X x)
  have lift (x) (h : Box B (X x)) : Box (arityAt k*B) (Y x) := expand_bounded pj h
  have ok : Fits M Y (arityAt k*B) := by
    intro a b c z l
    obtain ⟨sa,sb,sc,sz,line⟩ := fit a b c z l
    exact ⟨lift _ sa,lift _ sb,lift _ sc,lift _ sz,expand_line line⟩
  have good (x) (hx : x∈xs) := lift x (bound x hx)
  have price : blocksAt k i*extra k i ≤ 2^(20*k) := by
    have a := width hk (by omega : i≤depth k)
    have b := Nat.le_trans (extra_le hk i) (mulPow a (by decide : 2≤2^1))
    exact Nat.le_trans (mulPow a b) (pow2 (by have := depth_le hk;omega))
  have pos := Nat.mul_pos (positive k i) (show 0<extra k i from Nat.succ_pos _)
  refine ⟨Y,w*(blocksAt k i*extra k i),Nat.mul_pos pw pos,?_,ok,good,?_⟩
  · rw [Nat.pow_succ _ i]; exact Nat.mul_le_mul wle price
  rw [Nat.pow_succ (outerSize k),Nat.pow_succ (replySize k),Nat.succ_mul i]
  exact report.step pj (extra_le hk i) iso ok good u

theorem run {Z : β → Point (dim k)} (hk : 4≤k) (hi : i≤depth k)
    (bound : ∀ x∈xs, Inside (radixAt k) (Z x)) :
    StageAt xs (restricted xs (aligned Z)) k i (lengthAt k i) (blocksAt k i) (boundAt k i) := by
  induction i with
  | zero =>
    rw [boundAt,Nat.pow_zero,Nat.one_mul]
    unfold StageAt
    simp only [Nat.pow_zero,Nat.zero_mul]
    refine ⟨fun x _ => Z x,1,by decide,Nat.le_refl _,?_,fun x hx _ => bound x hx,?_⟩
    · rintro a b c z ⟨ha,hb,hc,hz,line,_⟩
      exact ⟨fun _ => bound a ha,fun _ => bound b hb,fun _ => bound c hc,
        fun _ => bound z hz,fun _ => line⟩
    exact start xs (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  | succ i ih =>
    have prev := ih (by omega)
    have step : lengthAt k i = lengthAt k (i+1)*2 := by
      have := depth_le hk
      unfold lengthAt
      rw [← Nat.pow_succ,show (12*k-(i+1)).succ=12*k-i by omega]
    rw [step] at prev
    have h := sensors hk hi
    have eq : boundAt k (i+1)=arityAt k*boundAt k i := by
      rw [boundAt,boundAt,Nat.pow_succ',Nat.mul_assoc]
    rw [eq,blocksAt] at h ⊢
    exact advance hk hi prev h

theorem terminal (hk : 4≤k) :
    Cost ((2*boundAt k (depth k)+1)^lengthAt k (depth k))
      (12*k+6+2*ell k+2*ell (ell k)) := by
  have a := fits_base hk (Nat.le_refl _)
  have bits : bitsAt k (depth k)=2^(2*ell k+2*ell (ell k)+1) := by
    rw [bitsAt];unfold depth digits;congr 1;omega
  have baseCost : Cost (base (bitsAt k (depth k))) (2*ell k+2*ell (ell k)+3) := by
    unfold base side
    rw [bits]
    have z := narrow (Nat.le_refl (2^(2*ell k+2*ell (ell k)+1)))
    exact (((tiny (by decide : 2≤2^1)).mul z).succ).up (by omega)
  have h := (baseCost.pow (Nat.le_refl (2^depth k))).lower
    (show 2*boundAt k (depth k)+1≤_ from a)
  have := depth_le hk
  exact (h.pow (Nat.le_refl (2^(12*k-depth k)))).up (by omega)

theorem probes (hk : 4≤k) (h : w≤(2^(20*k))^depth k) :
    Cost (w*blocksAt k (depth k)) (12+2*ell k) := by
  rw [← Nat.pow_mul] at h
  have dep := Nat.le_trans (depth_le hk) (times (by decide : 7≤2^3) k)
  have a := (narrow (mulPow (times (by decide : 20≤2^5) k) dep)).lower h
  have b := (narrow (short_nat (by omega : 0<k)
    (show depth k+4≤128*k by have := depth_le hk;omega))).lower (width hk (Nat.le_refl _))
  exact (a.mul b).up (by omega)

theorem inner (hk : 4≤k) (h : w≤(2^(20*k))^depth k) :
    Cost ((w*blocksAt k (depth k)*(replySize k^depth k*
      (guardSize k*(2*boundAt k (depth k)+1)^lengthAt k (depth k))))^
      (32*arityAt k*path k)) (priceAt k) := by
  have a : Cost (guardSize k) (innerLog k) := Nat.le_refl _
  have ans := a.mul ((a.pow (by decide : 2≤2^1)).mul
    (a.mul (a.pow (Nat.le_refl (2^fanBits k)))))
  have all := ans.pow (Nat.le_trans (depth_le hk) (times (by decide : 7≤2^3) k))
  have e := mulPow (mulPow (by decide : 32≤2^5) (Nat.le_refl (2^fanBits k)))
    (times (by decide : 128≤2^7) k)
  have b := (probes hk h).mul (all.mul (a.mul (terminal hk)))
  have v := ell_le (ell_pos k)
  exact (b.pow e).up (by unfold innerLog fanBits priceAt;omega)

theorem scheme (hk : 4≤k) :
    Palette (dim k) (radixAt k) (trials k) (alphabet (priceAt k)) (alphabet (priceAt k)) := by
  intro β xs Z size bound
  have pk : 0<k := by omega
  obtain ⟨X,w,pw,le,_,b,ok⟩ := run hk (Nat.le_refl _) bound
  have bundle := ok.close (Nat.two_pow_pos _) b
  have room : 2*(depth k*slack k)≤2^precision k := by
    have dep := Nat.le_trans (depth_le hk) (times (by decide : 7≤2^3) k)
    apply Nat.le_trans (mulPow (by decide : 2≤2^1) (mulPow dep (Nat.le_refl _)))
    exact pow2 (by unfold precision;have := ell_le pk;omega)
  have many : 2*trials k≤2^path k := by
    rw [trials,← Nat.pow_succ'];exact pow2 (by unfold path;omega)
  have final := bundle.pairing (Nat.two_pow_pos _) room (Nat.mul_pos pw (positive ..))
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.two_pow_pos _) size many
  have a : Cost (outerSize k) (outerLog k) := Nat.le_refl _
  have c := (trials_cost pk).mul (a.pow
    (Nat.le_trans (depth_le hk) (times (by decide : 7≤2^3) k)))
  exact final.enlarge (c.up (by unfold outerLog priceAt;omega : _≤priceAt k)).le (inner hk le).le

end
end PathWeaverFormal.Alternating.Balanced
