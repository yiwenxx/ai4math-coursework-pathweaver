import PathWeaverFormal.Roth.Cluster.Half

/-! A single round with a variable moment and a fixed number of trials. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n h j d e v u m E D V₀ S₀ : Nat} [NeZero n] {S : Source n}
    {B A X W V U T : Part n} {a : Real} {r : Primitive n}

theorem send {Z : Nat → Nat} {offset : Nat} (price : Price S B h)
    (bounds : ∀ t, t≤D → ∀ H : Part n, H ⊆ U → Loss W H t →
      energy S B H^orderK j<dy (Z t+offset+1))
    (uw : U.xs.length≤2*W.xs.length) (inc : V ⊆ U)
    (win : Window Z E D S₀ V₀ 8192 u d e v)
    (pv : 0<v) (room : d+fee h j+(10+j)+(h*upperOrder j (2*v)+2)≤e)
    (pm : 0<m) (few : 8*2^(10+j)≤2^(2*v))
    (many : 16*u≤m) (hv : 4≤v) (pos : 0<v*u) (enough : 4*2^(10+j)≤2^(v*u))
    (sx : X ⊆ V) (lx : Loss W X d)
    (record : dy (Z d+offset)≤energy S B X^orderK j) (pa : 17/16≤energy S B X)
    (dom : Dominated r A B S)
    (plus : ∀ y ∈ V, ∀ z ∈ T, y+z ∈ U)
    (diff : ∀ x ∈ V, ∀ z ∈ T, ∀ t ∈ T, x+(z-t) ∈ U) :
    ∃ Z, Z ⊆ T ∧ Loss T Z (1+(D+1)*m) ∧
      ∀ D' (P : Source n), StillAt r Z j D' 2 → P.mu=smooth A D' →
        ∃ I, I ⊆ V ∧ Loss W I e ∧ (1-17*eps j)*energy S B X≤energy P B I := by
  let k := orderK j
  have pk := orderK_pos j
  let M := energy S B X
  have nn : 0≤M := cross_nonneg _ _ _ _
  have keep := kept pa (show (1-eps j)*M≤M by
    have := R.mul0 (le_of_lt (ep j)) nn;grind only)
  have big := le_trans keep.1 keep.2
  obtain ⟨Y,sy,ly,near⟩ := keep_high price j big
  have sub := Part.trans sy sx
  have loss := lx.trans ly
  have cap (H : Part n) (sub : H ⊆ U) (l : Loss W H e) : energy S B H^k≤2*M^k := by
    have h := bounds e win.cap _ sub l
    rw [win.stable,dy.add (Z d+offset),dy.one,CommRing.mul_comm] at h
    exact le_trans (le_of_lt h) (R.mulL record (by grind only))
  have bound : capAt S B W U k e ((1-2*delta j)*M) := fun H p l => lowered nn (cap H p l)
  have ord : k*v≤upperOrder j (2*v) := by
    unfold upperOrder k
    rw [Nat.mul_comm (orderK j),Nat.mul_assoc]
    omega
  have len := Nat.mul_le_mul_left h ord
  have layers := rows price bounds uw win pv pk (by omega : d+fee h j+(h*(k*v)+2)≤e)
    loss (Part.trans sub inc) nn record (R.mul0 (le_of_lt (bar_pos j)) (by grind only)) (threshold j nn)
  obtain ⟨Z,t,s,l,w⟩ := keep_mean price bound keep.1 keep.2 (premium j nn) pv room inc sub loss
    (Nat.le_refl _) near pm few many hv pos enough layers uw plus diff
  have le := win.cap
  refine ⟨Z,s,l.more (Nat.add_le_add_left (Nat.mul_le_mul_right m (by omega)) _),
    fun D' P still eq => ?_⟩
  have ey := cap_factor (j:=j) nn (cap Y (Part.trans sub inc) (loss.more (by omega)))
  have ex : energy S B X≤(1+eps j)*M := by
    have := R.mul0 (le_of_lt (ep j)) nn
    change M≤_
    grind only
  rcases transfer_half still dom eq nn ey ex (le_trans (success j nn) w) with g|g
  · exact ⟨Y,sub,loss.more (by omega),g⟩
  · exact ⟨X,sx,lx.more (by omega),g⟩

end
end PathWeaverFormal.Roth.Restart.Cluster
