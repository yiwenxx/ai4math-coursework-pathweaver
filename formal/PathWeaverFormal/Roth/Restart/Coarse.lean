import PathWeaverFormal.Roth.Restart.Parameters

/-! Coarse mesh. Its first segment reaches the incoming loss to within one rounding error. -/
namespace PathWeaverFormal.Roth.Restart
variable {b j i s t : Nat}

def longStep (b j : Nat) := entry b j/span b j+1
def shortStep (b j : Nat) := 1024*(ht j*order b j)
def mesh (b j i : Nat) := min i (span b j)*longStep b j + (i-span b j)*shortStep b j

theorem mesh_center (b j : Nat) :
    entry b j ≤ mesh b j (span b j) ∧ mesh b j (span b j) ≤ entry b j+span b j := by
  have a := Nat.lt_mul_div_succ (entry b j) (span_pos b j)
  have c := Nat.mul_div_le (entry b j) (span b j)
  simp only [mesh,Nat.min_self,Nat.sub_self,Nat.zero_mul,Nat.add_zero,longStep,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_add,Nat.mul_one] at a
  omega

namespace Index
variable (p : Index b j)
include p

theorem grid_length : span b j * shortStep b j=2^22*portion b j := by
  have := p.len
  simp only [span,shortStep,order,ht,portion,show 1024=2^10 by decide,← Nat.pow_add]
  congr 1;omega

theorem steps : shortStep b j≤longStep b j := by
  have l : shortStep b j≤entry b j/span b j := by
    apply (Nat.le_div_iff_mul_le (span_pos b j)).mpr
    rw [Nat.mul_comm,p.grid_length]
    have := slice (b:=b) (j:=j)
    have := p.entry_lower
    omega
  unfold longStep;omega

theorem step_upper : longStep b j≤2^(43+64*b+35*j) := by
  apply (Nat.div_lt_iff_lt_mul (span_pos b j)).mpr
  have h := p.len
  have eq : 2^(43+64*b+35*j)*span b j=2^43*base b^4 := by
    simp only [span,base,← Nat.pow_add,← Nat.pow_mul]
    congr 1;omega
  rw [eq]
  have := entry_upper (b:=b) (j:=j)
  have := Nat.pow_pos (n:=4) (base_pos b)
  omega

theorem mesh_step (i : Nat) :
    mesh b j i+shortStep b j ≤ mesh b j (i+1) ∧
    mesh b j (i+1) ≤ mesh b j i+longStep b j := by
  have s := p.steps
  unfold mesh
  by_cases h : i<span b j
  · rw [Nat.min_eq_left (by omega : i≤span b j),Nat.min_eq_left h,
      Nat.sub_eq_zero_of_le (by omega : i≤span b j),Nat.sub_eq_zero_of_le h,Nat.succ_mul]
    omega
  · rw [Nat.min_eq_right (by omega : span b j≤i),Nat.min_eq_right (by omega : span b j≤i+1),
      show i+1-span b j=i-span b j+1 by omega,Nat.succ_mul]
    omega

theorem mesh_range {l : Nat} (a : s≤l) : mesh b j s≤mesh b j l ∧
    mesh b j l ≤ mesh b j s+(l-s)*longStep b j := by
  induction l with
  | zero => have : s=0 := by omega
            subst s;simp
  | succ l ih =>
    by_cases e : s=l+1
    · subst s;simp
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := p.mesh_step l
    rw [show l+1-s=l-s+1 by omega,Nat.succ_mul]
    omega

theorem mesh_cap (l : i≤10*span b j) : mesh b j i ≤ coarse b j := by
  apply Nat.le_trans (p.mesh_range l).1
  have a := (mesh_center b j).2
  have := full (b:=b) (j:=j)
  simp only [mesh,Nat.min_self,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at a
  rw [mesh,Nat.min_eq_right (by omega : span b j≤10*span b j),
    show 10*span b j-span b j=9*span b j by omega,Nat.mul_assoc 9,p.grid_length]
  unfold coarse;omega

theorem mesh_width (t : Nat) :
    65536*(2^j*t)*longStep b j≤t*width b j := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ p.step_upper)
  rw [show ∀ x : Nat, 65536*(2^j*t)*x = t*(2^16*2^j*x) from
    fun x => by rw [show 65536=2^16 by decide];ac_rfl]
  apply Nat.mul_le_mul_left
  simp only [width,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end Index

/-- Translate the old numerical selector around the incoming record. -/
theorem find_slice {z : Nat → Nat} {a w : Nat} (pa : 0<a) (time : 2*w≤a)
    (eq : a=2^w) (high : 16*a≤z a) :
    (∃ i, i≤10*a ∧ 64*a*a≤z i) ∨
    (∃ i, i<10*a ∧ z a≤z i+8*a ∧ Stable z a 1 i) := by
  let y i := 64*a+(z i+16*a-z a)
  rcases RothEnvelope.select (z := y) pa (by decide : 1≤1) time
    (by rw [Nat.mul_one,eq];exact Nat.le_refl _) (by unfold y;omega) with
    ⟨i,l,h⟩|⟨i,l,h,fr,g⟩|⟨i,l,h,_⟩
  · unfold y at h
    rw [Nat.mul_one,Nat.mul_add,Nat.mul_one] at h
    exact .inl ⟨i,l,by omega⟩
  · unfold y at h fr g
    refine .inr ⟨i,l,by omega,by omega,fun t s pt r => ?_⟩
    have trim (A B C D E F : Nat) (p : E≤D+8*A)
        (u : 64*A+(B+16*A-E)+(64*A+(C+16*A-E))+F≤2*(64*A+(D+16*A-E))) :
        B+C+F≤2*D := by omega
    exact trim _ _ _ _ _ _ (by omega) (g t s pt r)
  · unfold y at h
    rw [Nat.mul_add,Nat.mul_one] at h
    exact .inl ⟨i,by omega,by omega⟩
end PathWeaverFormal.Roth.Restart
