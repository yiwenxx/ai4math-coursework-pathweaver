import PathWeaverFormal.Roth.Cluster.Deviation

/-! Move the vectors of a low-profile row halfway towards the witness mean. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n h j m v d : Nat} [NeZero n] {S : Source n} {B W U X Y Z : Part n} {a : Real}

def middle (S : Source n) (B X : Part n) (x i : G n) :=
  raw S B x i-1/2*centered S B X x i

theorem middle_raw (S : Source n) (B X : Part n) (x y : G n) :
    gram (space n) (middle S B X) (raw S B) x y=
      1/2*(F S B (x-y)+profile S B X y) := by
  have u : gram (space n) (middle S B X) (raw S B) x y=
      gram (space n) (raw S B) (raw S B) x y-
      1/2*gram (space n) (raw S B) (centered S B X) y x := by
    unfold gram
    rw [← sm.mul,← sm.sub]
    exact sm.eq (fun _ _ => by unfold middle;grind only)
  have flip : F S B (y-x)=F S B (x-y) := by
    rw [←uncentered,←uncentered]
    exact sm.eq (fun _ _ => CommRing.mul_comm ..)
  rw [u,uncentered,one_side,flip]
  grind only

theorem middle_middle (S : Source n) (B X : Part n) (x y : G n) :
    gram (space n) (middle S B X) (middle S B X) x y=
      1/4*(F S B (x-y)+profile S B X y+profile S B X x+energy S B X) := by
  have u : gram (space n) (middle S B X) (middle S B X) x y=
      gram (space n) (middle S B X) (raw S B) x y-
      1/2*(gram (space n) (raw S B) (centered S B X) x y-
        1/2*gram (space n) (centered S B X) (centered S B X) x y) := by
    unfold gram
    rw [← sm.mul,← sm.sub,← sm.mul,← sm.sub]
    exact sm.eq (fun _ _ => by unfold middle;grind only)
  rw [u,middle_raw,one_side,both_sides]
  unfold defect
  grind only

def bar (j : Nat) := 1-1/4*eps j
def shrink (j : Nat) := 1-1/3*eps j

theorem shrink_pos (j : Nat) : 0<shrink j := by
  have := small j;unfold shrink;grind only

theorem gap (j : Nat) : 32*shrink j^orderK j≤bar j^orderK j := by
  have pe := ep j
  have cs := shrink_pos j
  have gain : 32≤(1+1/16*eps j)^orderK j := by
    have z : (orderK j:Real)*eps j=4096 := by
      rw [orderK,dy.cast,show 22+j=12+(10+j) by omega,dy.add,Semiring.mul_assoc,cancel,Semiring.mul_one]
      unfold dy;grind only
    exact le_trans (by grind only) (dy.bernoulli (by grind only : 0≤1/16*eps j) _)
  apply le_trans (R.mulR gain (R.pow0 (le_of_lt cs) _))
  rw [← CommSemiring.mul_pow]
  apply R.pow_le (R.mul0 (by grind only) (le_of_lt cs))
  have := R.sq (eps j)
  unfold shrink bar;grind only

theorem plain (price : Price S B h) (bound : capAt S B W U (orderK j) m a)
    (pa : 1≤a) (pv : 0<v) (room : d+(h*upperOrder j v+2)≤m)
    (py : Y ⊆ U) (ly : Loss W Y d) :
    moment S B Y Y (v*orderK j)≤(8:Real)^v*a^(v*orderK j) := by
  have lo := Nat.mul_le_mul_left h (show v*orderK j≤upperOrder j v from Nat.le_succ _)
  obtain ⟨b,p,z,q⟩ := raw_sift price bound pa (Nat.mul_pos pv (orderK_pos j)) (by omega) py ly
  have le := R.pow_le (R.pow0 p _) z v
  rw [CommSemiring.mul_pow] at le
  apply le_trans q
  rw [Nat.mul_comm,pow_mul,pow_mul,show (8:Real)=2*4 by grind only,CommSemiring.mul_pow,Semiring.mul_assoc]
  exact R.mono (by simpa only [Semiring.pow_one] using R.pow_mono (by grind only : (1:Real)≤2) pv)
    le (by grind only) (by have := R.pow0 (R.pow0 p (orderK j)) v;grind only)

theorem mixed (price : Price S B h) (bound : capAt S B W U (orderK j) m a)
    (pa : 1≤a) (pv : 0<v) (room : d+(h*upperOrder j v+2)≤m)
    (pz : Z ⊆ U) (lz : Loss W Z d) (hi : energy S B X≤(1+eps j)*a)
    (bad : ∀ x ∈ Z, profile S B X x≤(1-2*eps j)*a) :
    mean Z Z (fun x z => gram (space n) (middle S B X) (middle S B X) x z^(v*orderK j)) ≤
      (shrink j*shrink j)^(v*orderK j)*(16^v*a^(v*orderK j)) := by
  let r := v*orderK j
  have p := R.sq (shrink j)
  have p0 : 0≤a := by grind only
  have self (x) (hx : x ∈ Z) (z) (hz : z ∈ Z) :
      gram (space n) (middle S B X) (middle S B X) x z^r ≤
        (shrink j*shrink j)^r*(F S B (x-z)^r+a^r) := by
    rw [middle_middle]
    have pos := F_nonneg S B (x-z)
    have nn (w) : 0≤profile S B X w := Part.avg_lo (fun _ _ => F_nonneg _ _ _)
    have e := cross_nonneg S B X X
    have base : 0≤1/4*(F S B (x-z)+profile S B X z+profile S B X x+energy S B X) := by
      have := nn z;have := nn x;unfold energy;grind only
    have hx' := bad x hx
    have hz' := bad z hz
    have := R.mul0 (le_of_lt (ep j)) p0
    have q := small j
    have q' := R.mulR (R.sq (eps j)) p0
    have q'' := R.mulR (R.sq (eps j)) pos
    by_cases le : F S B (x-z)≤a
    · apply le_trans _ (R.mulL (show a^r≤F S B (x-z)^r+a^r by have := R.pow0 pos r;grind only) (R.pow0 p r))
      rw [← CommSemiring.mul_pow]
      apply R.pow_le base
      unfold shrink;grind only
    · apply le_trans _ (R.mulL (show F S B (x-z)^r≤F S B (x-z)^r+a^r by
          have := R.pow0 p0 r;grind only) (R.pow0 p r))
      rw [← CommSemiring.mul_pow]
      apply R.pow_le base
      have := R.mulR (by grind only : a≤F S B (x-z)) (by grind only : 0≤3-8/3*eps j)
      unfold shrink;grind only
  apply le_trans (mean_le self)
  rw [mean_mul,mean_add]
  apply R.mulL _ (R.pow0 p _)
  have c : mean Z Z (fun _ _ => a^r)=a^r := by simp only [mean,Part.avg_const]
  rw [c]
  have u := plain price bound pa pv room pz lz
  change moment S B Z Z r+a^r≤(16:Real)^v*a^r
  have z := R.one_le_pow (show (1:Real)≤8 by grind only) v
  have t : (2:Real)≤2^v := by simpa only [Semiring.pow_one] using R.pow_mono (by grind only : (1:Real)≤2) pv
  have w := R.mulR (R.mulR t (by grind only : (0:Real)≤8^v)) (R.pow0 p0 r)
  have := R.mulR z (R.pow0 p0 r)
  rw [show (16:Real)=2*8 by grind only,CommSemiring.mul_pow]
  unfold r at *
  grind only

theorem low_rows (price : Price S B h) (bound : capAt S B W U (orderK j) m a)
    (pa : 1≤a) (pv : 0<v) (room : d+(h*upperOrder j v+2)≤m)
    (py : Y ⊆ U) (ly : Loss W Y d) (near : close S B X Y a) (lo : a≤energy S B X)
    (pz : Z ⊆ U) (lz : Loss W Z d) (hi : energy S B X≤(1+eps j)*a)
    (bad : ∀ x ∈ Z, profile S B X x≤(1-2*eps j)*a) :
    2^v*Shell.total Z.xs (fun x => cnt Y.xs (fun y => bar j*a≤F S B (x-y)))≤
      Z.xs.length*Y.xs.length := by
  let r := v*orderK j
  let c := shrink j
  let L (x y) := gram (space n) (middle S B X) (raw S B) x y
  have pc : 0<c := shrink_pos j
  have p : 0<a := by grind only
  have est : mean Z Y (fun x y => L x y^r)≤c^r*(16^v*a^r) := by
    have t := compare (space n) (middle S B X) (raw S B) Z Y r c
    simp only [uncentered,CommSemiring.mul_pow] at t
    have b := mixed price bound pa pv room pz lz hi bad
    have u := plain price bound pa pv room py ly
    have w := R.mulR (R.pow_le (by grind only : (0:Real)≤8) (by grind only : (8:Real)≤16) v)
      (R.pow0 (le_of_lt p) r)
    have hi' := R.mulL (le_trans u w) (R.sq (c^r))
    apply R.cancelL (R.powP pc r)
    rw [CommSemiring.mul_pow] at b
    unfold moment at hi'
    unfold r c L mean space at *
    grind only
  let A := c^r*(16^v*a^r)
  have pos : 0<A := R.mulP (R.powP pc _) (R.mulP (R.powP (by grind only) _) (R.powP p _))
  apply infrequent (C:=1) (g:=fun x y => L x y^r) _ pos (by rw [Semiring.one_mul];exact est)
  intro x _ y hy
  rw [Semiring.one_mul]
  have close' := near y hy
  split
  next hit =>
    rw [Semiring.mul_one]
    have z : A*dy v≤(bar j*a)^r := by
      have low := R.pow_le (R.mul0 (by grind only : (0:Real)≤32)
        (R.pow0 (le_of_lt pc) _)) (gap j) v
      rw [CommSemiring.mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (orderK j)] at low
      have := R.mulR low (R.pow0 (le_of_lt p) r)
      rw [CommSemiring.mul_pow]
      rw [show (32:Real)=2*16 by grind only,CommSemiring.mul_pow] at this
      unfold A c r dy at *
      grind only
    apply le_trans z
    apply R.pow_le (R.mul0 (by have := small j;unfold bar;grind only) (le_of_lt p))
    unfold L
    rw [middle_raw]
    have := R.mul0 (le_of_lt (ep j)) (le_of_lt p)
    unfold bar at *
    grind only
  next =>
    rw [Semiring.mul_zero]
    apply R.pow0
    unfold L
    rw [middle_raw]
    have := F_nonneg S B (x-y)
    grind only

end
end PathWeaverFormal.Roth.Restart.Cluster
