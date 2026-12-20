import PathWeaverFormal.Roth.Cluster.Center

/-! Trading a stable energy bound for high moments of every sufficiently large subpopulation. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n j t h d m K : Nat} {S : Source n} {B W U X Y : Part n} {a b : Real}

def orderK (j : Nat) := 2^(22+j)
def scaleC (j : Nat) := dy (16+j)
def delta (j : Nat) := eps (14+j)
def upperOrder (j t : Nat) := t*orderK j+1

theorem orderK_pos (j : Nat) : 0<orderK j := Nat.two_pow_pos _
theorem scaleC_pos (j : Nat) : 0<scaleC j := dy.pos _
theorem scaleC_cancel (j : Nat) : scaleC j*eps j=64 := by
  rw [scaleC,show 16+j=6+(10+j) by omega,dy.add,Semiring.mul_assoc,cancel,Semiring.mul_one]
  unfold dy;grind only
theorem compareK (j : Nat) : 32*scaleC j≤(orderK j:Real) := by
  rw [orderK,dy.cast,scaleC,show (32:Real)=dy 5 by unfold dy;grind only,←dy.add]
  exact dy.mono (by omega)
theorem delta_pos (j : Nat) : 0<delta j := ep _
theorem delta_small (j : Nat) : delta j≤eps j := by
  apply R.cancelL (dy.pos (10+j))
  rw [cancel]
  have t := R.mulR (dy.mono (show 10+j≤10+(14+j) by omega)) (le_of_lt (delta_pos j))
  exact le_trans t (le_of_eq (cancel _))
theorem delta_cancel (j : Nat) : 4*(orderK j:Real)*delta j=1 := by
  rw [orderK,dy.cast,show (4:Real)=dy 2 by unfold dy;grind only,← dy.add,
    show 2+(22+j)=10+(14+j) by omega]
  exact cancel _

theorem bernoulli_neg (_p : 0≤a) (u : a≤1) (k : Nat) :
    1-(k:Real)*a ≤ (1-a)^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_zero];grind only
  | succ k ih =>
    rw [Semiring.natCast_succ,Semiring.pow_succ]
    apply le_trans _ (R.mulR ih (by grind only : 0≤1-a))
    have := R.mul0 (R.nat0 k) (R.sq a)
    grind only

theorem near_unit (j : Nat) : 1≤2*(1-2*delta j)^orderK j := by
  have := delta_pos j
  have := delta_small j
  have := small j
  have := bernoulli_neg (by grind only : 0≤2*delta j) (by grind only) (orderK j)
  have := delta_cancel j
  grind only

def capAt (S : Source n) (B W U : Part n) (K m : Nat) (a : Real) :=
  ∀ H : Part n, H ⊆ U → Loss W H m → energy S B H^K≤4*a^K

theorem capAt.cross_le [NeZero n] (bound : capAt S B W U K m a)
    (pa : 0≤a) (px : X ⊆ U) (lx : Loss W X m) (py : Y ⊆ U) (ly : Loss W Y m) :
    cross S B X Y^K≤4*a^K := by
  apply R.le_sq (by have := R.pow0 pa K;grind only)
  rw [←CommSemiring.mul_pow]
  apply le_trans (R.pow_le (R.sq _) (cauchy S B X Y) K)
  rw [CommSemiring.mul_pow]
  exact R.mono (bound X px lx) (bound Y py ly)
    (R.pow0 (cross_nonneg _ _ _ _) _) (by have := R.pow0 pa K;grind only)

theorem small_cross (pa : 0≤a) (_pb : 0≤b) (hk : 0<K) (h : b^K≤4*a^K) : b≤4*a := by
  apply R.of_pow (by grind only) hk
  rw [CommSemiring.mul_pow]
  exact le_trans h (R.mulR (by simpa only [Semiring.pow_one] using R.pow_mono (by grind only : (1:Real)≤4) hk) (R.pow0 pa _))

theorem raw_sift [NeZero n] (price : Price S B h) (bound : capAt S B W U K m a)
    (pa : 1≤a) (pv : 0<t) (room : d+(h*t+2)≤m)
    (px : X ⊆ U) (lx : Loss W X d) :
    ∃ b : Real, 0≤b ∧ b^K≤4*a^K ∧ moment S B X X t≤2*b^t := by
  by_cases e : 1≤moment S B X X t
  · obtain ⟨Y,Z,⟨py,ly⟩,⟨pz,lz⟩,v⟩ := sift_mean pv price e
    exact ⟨_,cross_nonneg _ _ _ _,bound.cross_le (by grind only) (Part.trans py px)
      ((lx.trans ly).more room) (Part.trans pz px) ((lx.trans lz).more room),v⟩
  · exact ⟨a,by grind only,by have := R.one_le_pow pa K;grind only,
      by have := R.one_le_pow pa t;grind only⟩

theorem short_moment [NeZero n] (price : Price S B h) (bound : capAt S B W U K m a)
    (pa : 1≤a) (pv : 0<t) (hk : 0<K) (room : d+(h*t+2)≤m)
    (px : X ⊆ U) (lx : Loss W X d) : moment S B X X t≤(8*a)^t := by
  obtain ⟨b,pb,z,q⟩ := raw_sift price bound pa pv room px lx
  have w : (2:Real)≤2^t := by
    simpa only [Semiring.pow_one] using R.pow_mono (by grind only : (1:Real)≤2) pv
  rw [show 8*a=2*(4*a) by grind only,CommSemiring.mul_pow]
  exact le_trans q (R.mono w (R.pow_le pb (small_cross (by grind only) pb hk z) t)
    (by grind only) (R.pow0 (by grind only) _))

theorem long_moment [NeZero n] (price : Price S B h) (bound : capAt S B W U K m a)
    (pa : 1≤a) (pv : 0<t) (hk : 0<K) (room : d+(h*(t*K+1)+2)≤m)
    (px : X ⊆ U) (lx : Loss W X d) :
    moment S B X X (t*K+1)≤(32:Real)^t*a^(t*K+1) := by
  obtain ⟨b,pb,z,q⟩ := raw_sift price bound pa (Nat.succ_pos _) room px lx
  apply le_trans q
  have p : 0≤a := by grind only
  have g : (8:Real)≤8^t := by
    simpa only [Semiring.pow_one] using R.pow_mono (by grind only : (1:Real)≤8) pv
  have w := R.mono (R.pow_le (R.pow0 pb K) z t) (small_cross p pb hk z)
    (R.pow0 (R.pow0 pb _) _) (by grind only)
  rw [CommSemiring.mul_pow] at w
  have l := R.mulR g (R.mul0 (R.pow0 (by grind only : (0:Real)≤4) t)
    (R.mul0 (R.pow0 (R.pow0 p K) t) p))
  rw [show (32:Real)=8*4 by grind only,CommSemiring.mul_pow,Semiring.pow_succ,
    Semiring.pow_succ,Nat.mul_comm t K,pow_mul,pow_mul]
  grind only

end
end PathWeaverFormal.Roth.Restart.Cluster
