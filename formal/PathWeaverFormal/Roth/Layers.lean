import PathWeaverFormal.Roth.EnergyGap

/-!
All success layers at once. H_j is tested only inside the larger
neighborhood. The witnesses produced by the second sieve lie in
different neighborhoods, which is why both records are used.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables Record
noncomputable section
variable {n q i j s h : Nat} {A B W V U X Y H : Part n} {M a : Real}

theorem step_room (p : 0<q) : q^2*q+2+(q^2*q+2) ≤ stride q := by
  have t : 0<q^3 := Nat.pow_pos p
  rw [show q^2*q=q^3 from (Nat.pow_succ q 2).symm]
  unfold stride
  omega

theorem step_loss (p : 0<q) (x : Loss W X (i*stride q+(q^2*q+2)))
    (y : Loss X Y (q^2*q+2)) : Loss W Y ((i+1)*stride q) := by
  apply (x.trans y).more
  rw [Nat.succ_mul]
  have := step_room p
  omega

theorem band_transfer (p : 0<q)
    (x : Loss W X (i*stride q+(q^2*q+2))) (y : Loss H Y (q^2*q+2))
    (jump : 2^(j*width q)*X.xs.length≤H.xs.length) (sj : s+65536*j=i+1) :
    Loss W Y (s*stride q) := by
  apply x.combine y jump
  have eq : s*stride q+j*width q=(i+1)*stride q := by
    rw [← sj,Nat.add_mul,Nat.mul_comm 65536,Nat.mul_assoc j 65536,width]
  rw [eq,Nat.succ_mul]
  have := step_room p
  omega

def Flat (A B W V U : Part n) (q : Nat) :=
  ∀ s, s≤10*q → band A B W U q s=band A B W V q s

theorem layers [NeZero n] (pq : 65536≤q) (size : Loss B A (q^2))
    (flat : Flat A B W V U q) (uw : U.xs.length ≤ 2*W.xs.length)
    (hi : i<10*q) (initial : 8*q≤band A B W V q i)
    (st : Stable (band A B W V q) q h i)
    (lx : Loss W X (i*stride q+(q^2*q+2))) (ly : Loss W Y (i*stride q+(q^2*q+2)))
    (sy : Y ⊆ V) (pm : 0≤M) (em : dy (band A B W V q i) ≤ M^(64*q))
    (pa : 0≤a) (eq : dy 32*a^q=1) :
    Empirical.Layers X.xs U.xs Y.xs (fun x y => a*M ≤ F A B (x-y)) (width q) := by
  intro j jp
  change cnt U.xs (Qualifies A B Y (a*M) j) ≤ 2^(j*width q)*X.xs.length
  have p : 0<q := by omega
  by_cases late : i+1<65536*j
  · apply Nat.le_trans (cnt_le _ _)
    apply Nat.le_trans uw
    apply Nat.le_trans (Nat.mul_le_mul_left 2 lx)
    rw [← Nat.mul_assoc,← Nat.pow_succ']
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    have l := Nat.mul_le_mul_right (stride q) (Nat.le_of_lt late)
    rw [Nat.succ_mul,Nat.mul_comm 65536,Nat.mul_assoc j 65536] at l
    have := step_room p
    unfold width
    omega
  · apply Classical.byContradiction
    intro no
    have jump := Nat.lt_of_not_ge no
    let H := U.keep (Qualifies A B Y (a*M) j) (Nat.lt_of_le_of_lt (Nat.zero_le _) jump)
    let s := i+1-65536*j
    have sj : s+65536*j=i+1 := by unfold s;omega
    have sH : H ⊆ U := Sift.sub_pick _ _
    have score := level_moment (H := H) pa eq pm
      (j := j) (Y := Y) (A := A) (B := B) (fun x hx => (Part.kept.mp hx).2)
    have big := level_big pq (le_trans (dy.mono initial) em) pm (by omega : 65536*j≤10*q) score
    obtain ⟨X',Y',⟨subX,hX⟩,⟨subY,hY⟩,mean⟩ := sift_mean p size big
    have ll := band_transfer p lx (Y := X') (H := H) hX (Nat.le_of_lt jump) sj
    have rr := step_loss p ly (Y := Y') hY
    have left : energy A B X'^(64*q)<dy (band A B W V q s+1) := by
      rw [← flat s (by omega)]
      exact cap size (Part.trans subX sH) ll
    exact forbid _ st jp sj pm em (le_trans score (R.mulL mean (dy.nn _))) left
      (cap size (Part.trans subY sy) rr)

#print axioms layers
end
end PathWeaverFormal.Roth
