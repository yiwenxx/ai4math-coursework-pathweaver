import PathWeaverFormal.Roth.Restart.Fine

/-! The high-energy branch has sufficient slope even with accuracy depending on j. -/
namespace PathWeaverFormal.Roth.Restart
variable {b j i s t : Nat}

private theorem compare {c k L J x y z : Nat} (pk : 0<k) (pl : 0<L)
    (slope : L*x+i≤L*y+s) (fw : z<y+k) (pt : 0<t) (eq : s+J*t=i+1)
    (budget : L*(2*c+12)*k≤J) :
    (t+c+1)*(2*k)+(x+1+(z+1))<2*y := by
  have step : 2*(t+c+1)+6≤(2*c+12)*t := by
    have := Nat.le_mul_of_pos_right c pt
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have cost := Nat.le_trans (Nat.mul_le_mul_left L (Nat.mul_le_mul_right k step))
    (show L*((2*c+12)*t*k)≤J*t by
      rw [show L*((2*c+12)*t*k)=L*(2*c+12)*k*t by ac_rfl]
      exact Nat.mul_le_mul_right _ budget)
  rw [Nat.add_mul,Nat.mul_assoc] at cost
  have saved : 2≤L*(2*k) := by rw [Nat.mul_left_comm];have := Nat.mul_pos pl pk;omega
  have aux : L*(x+(2*((t+c+1)*k)+4*k))<L*y := by
    rw [show 2*((t+c+1)*k)+6*k=2*((t+c+1)*k)+4*k+2*k by omega,Nat.mul_add] at cost
    rw [Nat.mul_add];omega
  have e := Nat.lt_of_mul_lt_mul_left aux
  rw [Nat.mul_left_comm (t+c+1)]
  omega

namespace Index
variable (p : Index b j)
include p

theorem gap_budget :
    slope j*(2*cut j+12)*precision b j≤jump b j := by
  have c : 2*cut j+12≤2^(8+j) := by
    have := cut_small j;have := Nat.two_pow_pos j
    rw [Nat.pow_add];omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ c))
  rw [p.precision_eq]
  simp only [jump,slope,← Nat.pow_add]
  have := p.len
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cut_pay : (cut j+2)*precision b j≤8*span b j*span b j := by
  have c : cut j+2≤2^(6+j) := by
    have := cut_small j;have := Nat.two_pow_pos j
    rw [Nat.pow_add];omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ c)
  rw [p.precision_eq]
  simp only [span,show 8=2^3 by decide,← Nat.pow_add]
  have := p.len;have := p.big
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem level_pay (l : jump b j*t≤2^45*window b j^2) :
    t*precision b j≤8*span b j*span b j := by
  apply Nat.le_of_mul_le_mul_left _ (jump_pos b j)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ l)
  rw [p.precision_eq]
  simp only [jump,span,window,show 8=2^3 by decide,← Nat.pow_mul,← Nat.pow_add]
  have := p.len
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fine_slice {Z : Nat → Nat} (lim : i+1≤2^45*window b j^2)
    (a : summit b j≤Z (i*fine j)) (fw : Z ((i+1)*fine j)<Z (i*fine j)+precision b j)
    (back : ∀ s, s≤i → slope j*Z (s*fine j)+i≤slope j*Z (i*fine j)+s) :
    Slice Z (ht j) (precision b j) (cut j) (width b j) 1 (i*fine j) ((i+1)*fine j) := by
  have hp := ht_pos j
  have ap := Nat.mul_pos (Nat.mul_pos (by decide : 0<32) (span_pos b j)) (span_pos b j)
  refine ⟨by decide,⟨0,rfl⟩,Nat.lt_of_lt_of_le ap a,?_,fw,_,precision_pos b j,
    (Nat.one_mul _).symm,fun t pt => ?_⟩
  · rw [Nat.succ_mul,Nat.mul_one]
    unfold fine;omega
  have w := p.fine_width t
  by_cases late : i+1<jump b j*t
  · exact .inl (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt late)) w)
  let s := i+1-jump b j*t
  have sj : s+jump b j*t=i+1 := by unfold s;omega
  have ss : s≤i := by have := Nat.mul_pos (jump_pos b j) pt;omega
  have q := Nat.mul_le_mul_right (fine j) (show s≤i+1 by omega)
  refine .inr ⟨_,q,?_,?_,compare (precision_pos b j) (Nat.two_pow_pos _) (back s ss) fw pt sj
    p.gap_budget⟩
  · rw [← sj,Nat.add_mul];omega
  · have g := p.level_pay (t:=t) (by omega)
    have h := p.cut_pay
    unfold summit at a
    rw [Nat.mul_assoc 32] at a
    rw [Nat.mul_assoc 8] at g h
    rw [Nat.add_mul] at h ⊢
    omega

theorem high_slice {Z : Nat → Nat} {d : Nat} (lim : d≤coarse b j)
    (high : 64*span b j*span b j≤Z d)
    (mono : ∀ {s t}, s≤t → Z s≤Z t)
    (cap : ∀ s, Z s≤ht j*precision b j) :
    ∃ d e, e≤exit b j ∧ (cut j+2)*precision b j≤Z d ∧
      Slice Z (ht j) (precision b j) (cut j) (width b j) 1 d e := by
  let m := d/fine j+1
  have m0 : m≤2^44*window b j^2 := p.fine_limit lim
  have u : d≤m*fine j := by
    unfold m;rw [Nat.mul_comm]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ d (fine_pos j))
  have f : slope j*summit b j+m≤slope j*Z (m*fine j) := by
    have := p.fine_high m0
    have a : summit b j+summit b j≤Z (m*fine j) := by
      apply Nat.le_trans _ (Nat.le_trans high (mono u))
      unfold summit;rw [Nat.mul_assoc 32,Nat.mul_assoc 64];omega
    have g := Nat.mul_le_mul_left (slope j) a
    rw [Nat.mul_add] at g;omega
  obtain ⟨i,l,a,fw,back⟩ := hill (z:=fun i => Z (i*fine j))
    (Nat.two_pow_pos _) (precision_pos _ _) f (fun _ => cap _)
  have le : i+1≤2^45*window b j^2 := by have := p.depth;have := ht_pos j;omega
  refine ⟨_,_,fine_room lim l,?_,p.fine_slice le a fw back⟩
  apply Nat.le_trans p.cut_pay
  apply Nat.le_trans _ a
  unfold summit;rw [Nat.mul_assoc 8,Nat.mul_assoc 32];omega
end Index
end PathWeaverFormal.Roth.Restart
