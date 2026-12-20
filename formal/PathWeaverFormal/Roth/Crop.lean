import PathWeaverFormal.Roth.Layers

namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical FiniteTables Record
noncomputable section
variable {n q i b h u : Nat} {A B W V U X Y : Part n} {M a : Real}

/-- The common inputs to smoothing. The local energy bound and the
success-layer estimate refer to the same two sets X and Y. -/
structure Crop (A B W V U : Part n) (q u h : Nat) (M a : Real)
    (X Y : Part n) : Prop where
  px : X ⊆ V
  py : Y ⊆ V
  lx : Loss W X (allowance q)
  ly : Loss W Y (allowance q)
  ex : energy A B X ≤ dy h*M
  ey : energy A B Y ≤ dy h*M
  levels : Empirical.Layers X.xs U.xs Y.xs (fun x y => a*M≤F A B (x-y)) u
  hit : 2^31 * Shell.total X.xs (fun x => cnt Y.xs (fun y => ¬ a*M≤F A B (x-y))) ≤
        X.xs.length*Y.xs.length

def Regime (q b u h : Nat) (M a : Real) :=
  (u=width q ∧ h=1 ∧ 17/16≤M ∧ 127/128≤a) ∨
  (u=width q ∧ h=b ∧ dy q≤M ∧ 127/128≤a) ∨
  (u=2^15*q^4 ∧ h=1 ∧ dy (q*b)≤M ∧ dy 32*a=1)

theorem regime_size (pq : 65536≤q) (hb : 8≤b) (r : Regime q b u h M a) :
    0<u ∧ 17/16≤M ∧ 0<a ∧ 1≤dy 32*a := by
  have pw : 0<width q := Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have d : 2≤dy q := le_trans (le_of_eq dy.one.symm) (dy.mono (by omega))
  have pos (l : 127/128≤a) : 1≤dy 32*a :=
    le_trans (by rw [dy.one];grind only : (1:Real)≤dy 1*(127/128))
      (R.mono (dy.mono (by decide)) l (dy.nn _) (by grind only))
  rcases r with ⟨r,_,m,t⟩|⟨r,_,m,t⟩|⟨r,_,m,t⟩
  · exact ⟨r ▸ pw,m,by grind only,pos t⟩
  · exact ⟨r ▸ pw,by grind only,by grind only,pos t⟩
  · have gt := dy.mono (Nat.le_mul_of_pos_right q (by omega : 0<b))
    have a0 := R.ltL (dy.nn 32) (by rw [Semiring.mul_zero,t];grind only :
      dy 32*0<dy 32*a)
    exact ⟨r ▸ Nat.mul_pos (by decide) (Nat.pow_pos (by omega)),by grind only,a0,le_of_eq t.symm⟩

private theorem cap_loss (hi : i≤10*q) {j : Nat} (l : j≤q^2) :
    i*stride q+j*(4*q^2)≤allowance q := by
  have a := Nat.mul_le_mul_right (stride q) hi
  have r := Nat.mul_le_mul_right (4*q^2) l
  apply Nat.le_trans (Nat.add_le_add a r)
  unfold stride allowance
  rw [show 10*q*(1024*q^3)+q^2*(4*q^2)=10244*q^4 by grind only]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem low_bound (p : 0<q) (pm : 0≤M) (h : dy (8*q)≤M^(64*q)) : 17/16≤M := by
  apply R.of_pow pm (by omega : 0<64*q)
  apply le_trans _ h
  rw [show 64*q=8*(8*q) by omega,pow_mul]
  exact R.pow_le (R.pow0 (by grind only) _)
    (by grind only : (17/16:Real)^(8:Nat)≤2) _

variable [NeZero n]

theorem stable_crop (pq : 65536≤q) (eq : q=2^(8*b))
    (size : Loss B A (q^2)) (flat : Flat A B W V U q) (uw : U.xs.length≤2*W.xs.length)
    (hi : i<10*q) (initial : 8*q≤band A B W V q i)
    (st : Stable (band A B W V q) q h i) :
    ∃ M a X Y, dy (band A B W V q i)≤M^(64*q) ∧ 17/16≤M ∧ 127/128≤a ∧
      Crop A B W V U q (width q) h M a X Y := by
  have p : 0<q := by omega
  have pos : 0<band A B W V q i := by omega
  obtain ⟨C,sub,cost,e⟩ := realize pos
  let M := energy A B C
  have pm : 0≤M := cross_nonneg _ _ _ _
  have high := low_bound p pm (le_trans (dy.mono initial) e)
  obtain ⟨a,pa,_,eq'⟩ := dy.threshold pq eq
  have mom : M^q≤moment A B C C q := Incidence.power _ _ _ _ p
  have t : dy 32*(a*M)^q≤moment A B C C q := by
    rw [CommSemiring.mul_pow,← Semiring.mul_assoc,eq',Semiring.one_mul]
    exact mom
  obtain ⟨X,Y,⟨sx,hx⟩,⟨sy,hy⟩,hit⟩ := sift_frequent p size
    (le_trans (R.one_le_pow (by grind only) _) mom) t
  have ax := Part.trans sx sub
  have ay := Part.trans sy sub
  have lx : Loss W X (i*stride q+(q^2*q+2)) := Loss.trans cost hx
  have ly : Loss W Y (i*stride q+(q^2*q+2)) := Loss.trans cost hy
  have room : i*stride q+(q^2*q+2)≤allowance q := by
    have a := cap_loss (i := i+1) hi (Nat.zero_le _)
    rw [Nat.zero_mul,Nat.add_zero,Nat.succ_mul] at a
    have := step_room p
    omega
  have up (Z : Part n) (zs : Z ⊆ V) (zl : Loss W Z (i*stride q+(q^2*q+2))) :
      energy A B Z≤dy h*M := by
    apply jump (by omega : 0<64*q) size e zs (s := (i+1)*stride q) _ st.1
    apply zl.more
    rw [Nat.succ_mul];have := step_room p;omega
  exact ⟨M,a,X,Y,e,high,pa,ax,ay,lx.more room,ly.more room,up X ax lx,up Y ay ly,
    layers pq size flat uw hi initial st lx ly ay pm e (by grind only) eq',hit⟩

theorem high_crop (pq : 65536≤q) (hb : 8≤b) (size : Loss B A (q^2))
    (uw : U.xs.length≤2*W.xs.length)
    (hi : i≤10*q) (big : 64*q*(q*b)≤band A B W V q i) :
    ∃ M a X Y, dy (q*b)≤M ∧ dy 32*a=1 ∧ Crop A B W V U q (2^15*q^4) 1 M a X Y := by
  have p : 0<q := by omega
  have r : 0<q*b := Nat.mul_pos p (by omega)
  have pos := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega : 0<64*q) r) big
  obtain ⟨C,sub,cost,e⟩ := realize pos
  let d (l : Nat) := i*stride q+l*(4*q^2)
  let g (l : Nat) := value A B W V (q^2) 1 (d l)
  have base : q*b≤g 0 := by
    have a := le_trans (dy.mono big) e
    rw [Nat.mul_comm (64*q),dy.mul] at a
    apply witness_le size
    refine ⟨C,sub,?_,?_⟩
    · simpa [d] using cost
    · rw [Semiring.pow_one]
      exact R.of_pow (cross_nonneg _ _ _ _) (by omega) a
  have endcap : g (q^2)≤q^2 := by
    unfold g
    exact Nat.le_trans (bound _ _ _ _ _ _ _) (Nat.le_of_eq (Nat.mul_one _))
  obtain ⟨l,lt,step⟩ := flat_step g (a := 1) (m := q^2) (by omega)
  have grow : q*b≤g l :=
    Nat.le_trans base (monotone size (Part.self V)
      (show d 0≤d l by unfold d;rw [Nat.zero_mul];omega))
  obtain ⟨P,ps,pl,pe⟩ := realize (show 0<g l by omega)
  let M := energy A B P
  let a := (dy 32)⁻¹
  have a1 : dy 32*a=1 := Field.mul_inv_cancel (Ne.symm (ne_of_lt (dy.pos _)))
  have m : dy (q*b) ≤ M := by
    rw [Semiring.pow_one] at pe
    exact le_trans (dy.mono grow) pe
  have m1 := le_trans (dy.one_le _) m
  have threshold : dy 32*(a*M)^1≤moment A B P P 1 := by
    rw [Semiring.pow_one,← Semiring.mul_assoc,a1,Semiring.one_mul,moment_one]
    exact le_refl _
  obtain ⟨X,Y,⟨sx,hx⟩,⟨sy,hy⟩,hit⟩ := sift_frequent (by decide : 0<1) size
    (by rw [moment_one];exact m1) threshold
  have room : d l+(q^2*1+2)≤d (l+1) := by
    have : 0<q^2 := Nat.pow_pos p
    unfold d
    rw [Nat.succ_mul l]
    omega
  have crop (Z : Part n) (sub' : Z ⊆ P) (le : Loss P Z (q^2*1+2)) :
      Z ⊆ V ∧ Loss W Z (allowance q) ∧ energy A B Z≤dy 1*M := by
    have sc := Part.trans sub' ps
    have ll := (pl.trans le).more room
    refine ⟨sc,ll.more (cap_loss hi lt),?_⟩
    exact jump (by decide : 0<1) size pe sc ll step
  obtain ⟨ax,lx,ex⟩ := crop X sx hx
  obtain ⟨ay,ly,ey⟩ := crop Y sy hy
  refine ⟨M,a,X,Y,m,a1,ax,ay,lx,ly,ex,ey,?_,hit⟩
  intro j jp
  apply Nat.le_trans (cnt_le _ _)
  apply Nat.le_trans uw
  apply Nat.le_trans (Nat.mul_le_mul_left 2 lx)
  rw [← Nat.mul_assoc,← Nat.pow_succ']
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have t : 0<q^4 := Nat.pow_pos p
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ jp)
  unfold allowance
  omega

theorem crop (pq : 65536≤q) (hb : 8≤b) (eq : q=2^(8*b))
    (size : Loss B A (q^2)) (wv : W ⊆ V) (flat : Flat A B W V U q)
    (uw : U.xs.length≤2*W.xs.length)
    (high : (5/4:Real)^High.exponent (q^2) ≤ moment A B W W (High.exponent (q^2))) :
    ∃ u h M a X Y, Regime q b u h M a ∧ Crop A B W V U q u h M a X Y := by
  rcases choose_band _ (by omega : 1≤b) eq (band_start pq size wv high) with
    ⟨i,l,m⟩|⟨i,l,m,st⟩|⟨i,l,m,st⟩
  · obtain ⟨M,a,X,Y,e,d,c⟩ := high_crop pq hb size uw l m
    exact ⟨_,_,_,_,_,_,Or.inr (Or.inr ⟨rfl,rfl,e,d⟩),c⟩
  · obtain ⟨M,a,X,Y,_,e,d,c⟩ := stable_crop pq eq size flat uw l m st
    exact ⟨_,_,_,_,_,_,Or.inl ⟨rfl,rfl,e,d⟩,c⟩
  · have lo := Nat.le_trans (by omega : 8*q≤64*q)
      (Nat.le_mul_of_pos_right (64*q) (by omega : 0<q))
    obtain ⟨M,a,X,Y,e,r,d,c⟩ := stable_crop pq eq size flat uw l (Nat.le_trans lo m) st
    have f := le_trans (dy.mono m) e
    rw [Nat.mul_comm (64*q),dy.mul] at f
    have g : dy q≤M := R.of_pow (by grind only) (by omega) f
    exact ⟨_,_,_,_,_,_,Or.inr (Or.inl ⟨rfl,rfl,g,d⟩),c⟩

#print axioms crop
end
end PathWeaverFormal.Roth
