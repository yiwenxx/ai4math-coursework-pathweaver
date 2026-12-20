import PathWeaverFormal.Roth.Restart.CoarseSlice

/-! A second mesh at unit sift order. A large starting record pays for the backwards slope. -/
namespace PathWeaverFormal.Roth.Restart
variable {b j i s t : Nat}

private theorem first {z : Nat → Nat} {A K m : Nat} (pos : 0<K)
    (h : K*A+m≤K*z m) :
    ∃ i, i≤m ∧ A≤z i ∧ ∀ s, s≤i → K*z s+i≤K*z i+s := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases earlier : ∃ u, u<m ∧ K*A+u≤K*z u
    · obtain ⟨u,l,g⟩ := earlier
      obtain ⟨i,t,a,c⟩ := ih u l g
      exact ⟨i,by omega,a,c⟩
    refine ⟨m,Nat.le_refl _,Nat.le_of_mul_le_mul_left (by omega) pos,fun s l => ?_⟩
    by_cases e : s=m
    · subst s;omega
    have : ¬ K*A+s≤K*z s := fun g => earlier ⟨s,by omega,g⟩
    omega

theorem hill {z : Nat → Nat} {A K m h k : Nat} (pos : 0<K) (pk : 0<k)
    (high : K*A+m≤K*z m) (cap : ∀ i, z i≤h*k) :
    ∃ i, i≤m+h ∧ A≤z i ∧ z (i+1)<z i+k ∧ ∀ s, s≤i → K*z s+i≤K*z i+s := by
  obtain ⟨i,l,a,g⟩ := first pos high
  suffices ∀ r t, t+r≤m+h+1 → h*k<z t+r*k → A≤z t →
      (∀ s, s≤t → K*z s+t≤K*z t+s) →
      ∃ i, i≤m+h ∧ A≤z i ∧ z (i+1)<z i+k ∧ ∀ s, s≤i → K*z s+i≤K*z i+s from
    this (h+1) i (by omega) (by rw [Nat.succ_mul];omega) a g
  intro r
  induction r with
  | zero =>
    intro t _ big
    rw [Nat.zero_mul] at big
    have := cap t
    omega
  | succ r ih =>
    intro t tm big at0 slope
    by_cases fine : z (t+1)<z t+k
    · exact ⟨t,by omega,at0,fine,slope⟩
    rw [Nat.succ_mul] at big
    refine ih (t+1) (by omega) (by omega) (by omega) ?_
    intro s hs
    by_cases st : s=t+1
    · subst s;omega
    have e := slope s (by omega)
    have := Nat.mul_lt_mul_of_pos_left (by omega : z t<z (t+1)) pos
    omega

def fine (j : Nat) := 1024*ht j
def slope (j : Nat) := 2^(45+6*j)
def jump (b j : Nat) := 2^(78+64*b-22*j)
def summit (b j : Nat) := 32*span b j*span b j

theorem fine_pos (j : Nat) : 0<fine j := Nat.mul_pos (by decide) (ht_pos _)
theorem jump_pos (b j : Nat) : 0<jump b j := Nat.two_pow_pos _

namespace Index
variable (p : Index b j)
include p

theorem fine_limit {d : Nat} (u : d≤coarse b j) :
    d/fine j+1≤2^44*window b j^2 := by
  apply (Nat.div_lt_iff_lt_mul (fine_pos j)).mpr
  rw [fine,show 2^44*window b j^2*(1024*ht j)=
    1024*(2^44*(window b j^2*ht j)) by ac_rfl,p.area]
  have := p.exit_upper
  have := coarse_exit (b:=b) (j:=j)
  have := Nat.pow_pos (n:=4) (base_pos b)
  unfold ceiling at *
  omega

omit p in
theorem fine_room {d : Nat} (u : d≤coarse b j) (l : i≤d/fine j+1+ht j) :
    (i+1)*fine j ≤ exit b j := by
  have h := Nat.mul_le_mul_right (fine j) l
  have v := Nat.div_mul_le_self d (fine j)
  rw [Nat.add_mul,Nat.succ_mul] at h
  rw [Nat.succ_mul]
  have c := coarse_exit (b:=b) (j:=j)
  rw [Nat.mul_comm (1024*ht j),Nat.add_mul,Nat.mul_comm (ht j) (1024*ht j)] at c
  unfold fine at *
  rw [Nat.mul_comm (ht j) (1024*ht j)] at h
  omega

theorem fine_high {m : Nat} (l : m≤2^44*window b j^2) :
    m≤slope j*summit b j := by
  apply Nat.le_trans l
  simp only [window,slope,summit,span,show 32=2^5 by decide,← Nat.pow_add,← Nat.pow_mul]
  have := p.len
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fine_width (t : Nat) : jump b j*t*fine j≤t*width b j := by
  rw [Nat.mul_comm (jump b j),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [jump,fine,width,ht,show 1024=2^10 by decide,← Nat.pow_add]
  have := p.len
  exact Nat.pow_le_pow_right (by decide) (by omega)
end Index
end PathWeaverFormal.Roth.Restart
