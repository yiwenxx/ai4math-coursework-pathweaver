import Init

/-!
Selection of a scale for the density increment argument in
ROTH-ENVELOPE.zh-CN.md. Given log energies b_i, use the integer observations
z i = floor (64 q (b_i+1)). Two extra units in the gap allowance absorb
rounding. This checks the whole selection argument independently of how the
extrema are obtained. It does not assume or formalize a Fourier inverse theorem.
-/
namespace PathWeaverFormal.RothEnvelope
variable {q b h i k s j w : Nat} {z : Nat → Nat}

def slope (z : Nat → Nat) (i : Nat) :=
  ∀ s, s ≤ i → z s+i ≤ z i+s

def stable (z : Nat → Nat) (q h i : Nat) :=
  z (i+1) < z i+64*q*h ∧
    ∀ j s, 0<j → s+65536*j=i+1 → z (i+1)+z s+64*(2*j+102) ≤ 2*z i

private theorem start (high : 80*q≤z q) :
    ∃ i, i≤q ∧ 72*q+i≤z i ∧ slope z i := by
  suffices ∀ u, 72*q+u ≤ z u → ∃ i, i≤u ∧ 72*q+i≤z i ∧ slope z i from
    this q (by omega)
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hi
    by_cases good : slope z u
    · exact ⟨u,Nat.le_refl _,hi,good⟩
    · have earlier : ∃ s, s<u ∧ 72*q+s≤z s := by
        apply Classical.byContradiction
        intro miss
        apply good
        intro s le
        by_cases lt : s<u
        · have a : ¬72*q+s≤z s := fun h => miss ⟨s,lt,h⟩
          omega
        · have : s=u := by omega
          rw [this]; exact Nat.le_refl _
      obtain ⟨s,lt,hs⟩ := earlier
      obtain ⟨a,b,c,d⟩ := ih s lt hs
      exact ⟨a,by omega,c,d⟩

private theorem growth (short : k≤i) (near : i≤k+2) (up : slope z k)
    (bad : ¬stable z q h i) {r : Nat} (cap : r≤64*q*h) (room : z k+r≤z i+64) :
    z i+r ≤ z (i+1) := by
  apply Nat.le_of_not_gt
  intro fail
  apply bad
  refine ⟨by omega,?_⟩
  intro j s p eq
  have := up s (by omega)
  omega

private theorem carry (p : 0<q) (a : 0<h) (up : slope z i)
    (none : ∀ j, i≤j → j<k → ¬stable z q h j)
    (l : i≤k) : slope z k := by
  have big : 1≤64*q*h := Nat.mul_pos (Nat.mul_pos (by decide) p) a
  obtain ⟨u,rfl⟩ := Nat.le.dest l
  clear l
  induction u with
  | zero => exact up
  | succ u ih =>
    rw [← Nat.add_assoc] at none ⊢
    have prev := ih (fun j l r => none j l (by omega))
    have step := growth (Nat.le_refl _) (by omega) prev (none (i+u) (by omega) (by omega))
      big (by omega)
    intro s le
    by_cases lt : s≤i+u
    · have := prev s lt
      omega
    · have : s=i+u+1 := by omega
      rw [this]; exact Nat.le_refl _

/-- Two more steps double the guaranteed increment until it reaches the cap. -/
private theorem doubling (p : 0<q) (a : 0<h) (up : slope z i)
    (none : ∀ j, i≤j → j<i+2*q → ¬stable z q h j) (t : Nat)
    (l : i+2*t≤k) (r : k<i+2*q) :
    z k+min (64*2^t) (64*q*h)≤z (k+1) := by
  induction t generalizing k with
  | zero =>
    apply growth (Nat.le_refl _) (by omega)
      (carry p a up (fun j l r => none j l (by omega)) (by omega))
      (none k (by omega) r) (Nat.min_le_right _ _)
    simp;omega
  | succ t ih =>
    have prev := ih (k := k-1) (by omega) (by omega)
    have prev' := ih (k := k-2) (by omega) (by omega)
    rw [show k-1+1=k by omega] at prev
    rw [show k-2+1=k-1 by omega] at prev'
    apply growth (k := k-2) (by omega) (by omega)
      (carry p a up (fun j l r => none j l (by omega)) (by omega))
      (none k (by omega) r) (Nat.min_le_right _ _)
    rw [Nat.pow_succ,← Nat.mul_assoc 64 (2^t) 2]
    omega

private theorem stage (p : 0<q) (a : 0<h) (up : slope z i)
    (time : 2*w≤q) (fast : q*h≤2^w) :
    (∃ j, i≤j ∧ j<i+2*q ∧ z i≤z j ∧ stable z q h j) ∨
    (z i+64*q*(q*h) ≤ z (i+2*q) ∧ slope z (i+2*q)) := by
  by_cases hit : ∃ j, i≤j ∧ j<i+2*q ∧ stable z q h j
  · obtain ⟨j,l,r,hj⟩ := hit
    have first : ∀ v, i≤v → v<i+2*q → stable z q h v →
        ∃ u, i≤u ∧ u<i+2*q ∧ z i≤z u ∧ stable z q h u := by
      intro v
      induction v using Nat.strongRecOn with
      | ind v ih =>
        intro lower upper hv
        by_cases some : ∃ u, i≤u ∧ u<v ∧ stable z q h u
        · obtain ⟨u,s,t,hu⟩ := some
          exact ih u t s (by omega) hu
        have sv := carry p a up (k := v) (fun u l r st => some ⟨u,l,r,st⟩) lower
        have := sv i lower
        exact ⟨v,lower,upper,by omega,hv⟩
    exact Or.inl (first j l r hj)
  · have none (u) (l : i≤u) (r : u<i+2*q) : ¬stable z q h u :=
      fun st => hit ⟨u,l,r,st⟩
    refine Or.inr ⟨?_,carry p a up (fun j l r => none j l (by omega)) (by omega)⟩
    have cum (u : Nat) (lim : u≤q) :
        z i+u*(64*q*h)≤z (i+q+u) := by
      induction u with
      | zero =>
        have := carry p a up (k := i+q) (fun j l r => none j l (by omega)) (by omega) i (by omega)
        simp only [Nat.zero_mul,Nat.add_zero]
        omega
      | succ u ih =>
        have prev := ih (by omega)
        have inc := doubling p a up none w (k := i+q+u) (by omega) (by omega)
        have cap : 64*q*h≤64*2^w := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ fast
        rw [Nat.min_eq_right cap] at inc
        rw [Nat.succ_mul,← Nat.add_assoc (i+q) u 1]
        omega
    have e := cum q (Nat.le_refl _)
    rw [show i+q+q=i+2*q by omega,show q*(64*q*h)=64*q*(q*h) by ac_rfl] at e
    exact e

theorem select (p : 0<q) (pos : 1≤b) (time : 2*w≤q) (fast : q*b≤2^w)
    (high : 80*q≤z q) :
    (∃ j, j≤10*q ∧ 64*q*(1+q*b)≤z j) ∨
    (∃ j, j<10*q ∧ 72*q≤z j ∧ stable z q 1 j) ∨
    (∃ j, j<10*q ∧ 64*q*(1+q)≤z j ∧ stable z q b j) := by
  obtain ⟨i,lt,start,up⟩ := start high
  have speed : q*1≤2^w := Nat.le_trans (Nat.mul_le_mul_left _ pos) fast
  rcases stage p (by decide : 0<1) up time speed with hit|⟨gain,next⟩
  · obtain ⟨j,l,r,lo,ok⟩ := hit
    exact Or.inr (Or.inl ⟨j,by omega,by omega,ok⟩)
  rw [Nat.mul_one] at gain
  have first : 64*q*(1+q)≤z (i+2*q) := by rw [Nat.mul_add,Nat.mul_one];omega
  rcases stage p pos next time fast with hit|⟨more,_⟩
  · obtain ⟨j,l,r,lo,ok⟩ := hit
    exact Or.inr (Or.inr ⟨j,by omega,by omega,ok⟩)
  · exact Or.inl ⟨i+2*q+2*q,by omega,by rw [Nat.mul_add,Nat.mul_one];omega⟩

theorem at_parameter (pos : 1≤b) (eq : q=2^(8*b)) (high : 80*q≤z q) :
    (∃ j, j≤10*q ∧ 64*q*(1+q*b)≤z j) ∨
    (∃ j, j<10*q ∧ 72*q≤z j ∧ stable z q 1 j) ∨
    (∃ j, j<10*q ∧ 64*q*(1+q)≤z j ∧ stable z q b j) := by
  subst q
  apply select (w := 16*b) (Nat.two_pow_pos _) pos _ _ high
  · have le : b≤2^b := Nat.le_of_lt Nat.lt_two_pow_self
    have big := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5+b≤8*b)
    rw [Nat.pow_add] at big
    omega
  · rw [show 16*b=8*b+8*b by omega,Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms at_parameter
end PathWeaverFormal.RothEnvelope
