import PathWeaverFormal.Roth.Restart.Coarse

/-! The first mesh either gives a usable certificate or forces a high record. -/
namespace PathWeaverFormal.Roth.Restart
variable {b j i s t : Nat}

private theorem two (j : Nat) : 2*j≤2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    have := Nat.lt_two_pow_self (n:=j)
    omega

namespace Index
variable (p : Index b j)
include p

omit p in
theorem time_span : 2*(64*b-35*j)≤span b j := two _

theorem cut_span : cut j≤span b j := by
  have g := p.plenty
  have e := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤12*j)
  have := cut_small j
  omega

theorem coarse_slice {Z : Nat → Nat}
    (start : 8*order b j≤Z (mesh b j (span b j)))
    (l : i<10*span b j)
    (lo : Z (mesh b j (span b j))≤Z (mesh b j i)+8*span b j)
    (st : Stable (fun s => Z (mesh b j s)) (span b j) 1 i) :
    Slice Z (ht j) (precision b j) (cut j) (width b j) (order b j)
      (mesh b j i) (mesh b j (i+1)) := by
  have o := order_pos b j
  have m := p.wide
  have z : 4*order b j≤Z (mesh b j i) := by omega
  have g := (p.mesh_step i).1
  unfold shortStep at g
  have q := Nat.mul_pos (ht_pos j) o
  refine ⟨o,⟨_,rfl⟩,by omega,by omega,?_,64,by decide,Nat.mul_comm _ _,?_⟩
  · have h := st.1
    dsimp only at h
    unfold precision;omega
  intro t pt
  have pay := p.mesh_width t
  by_cases late : i+1<65536*(2^j*t)
  · have u := (p.mesh_range (s:=0) (l:=i+1) (Nat.zero_le _)).2
    simp only [mesh,Nat.zero_min,Nat.zero_sub,Nat.zero_mul,Nat.zero_add,Nat.sub_zero] at u
    left
    exact Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt late)) pay)
  right
  let s := i+1-65536*(2^j*t)
  have sj : s+65536*(2^j*t)=i+1 := by unfold s;omega
  obtain ⟨le,a⟩ := p.mesh_range (s:=s) (l:=i+1) (by omega)
  rw [show i+1-s=65536*(2^j*t) by omega] at a
  refine ⟨mesh b j s,le,by omega,?_,?_⟩
  · have y := Nat.le_mul_of_pos_left t (Nat.two_pow_pos j)
    have := p.cut_span
    omega
  · have u := st.2 _ s (Nat.mul_pos (Nat.two_pow_pos j) pt) sj
    dsimp only at u
    have w := two j
    have d : t+2*j≤2^j*t+1 := by
      have h := Nat.mul_le_mul_right (t-1) (show 1≤2^j from Nat.two_pow_pos _)
      rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at h
      have := Nat.le_mul_of_pos_right (2^j) pt
      omega
    unfold cut
    omega

theorem coarse_or_high {Z : Nat → Nat} (start : 8*order b j≤Z (mesh b j (span b j))) :
    (∃ d, d≤coarse b j ∧ 64*span b j*span b j≤Z d) ∨
    (∃ d e, e≤exit b j ∧ Z (mesh b j (span b j))≤Z d+8*span b j ∧
      Slice Z (ht j) (precision b j) (cut j) (width b j) (order b j) d e) := by
  have := p.wide
  rcases find_slice (z:=fun i => Z (mesh b j i)) (span_pos b j)
    (time_span (b:=b) (j:=j)) rfl (by omega) with ⟨i,l,h⟩|⟨i,l,h,g⟩
  · exact .inl ⟨_,p.mesh_cap l,h⟩
  · have le := p.mesh_cap (i:=i+1) l
    have := coarse_exit (b:=b) (j:=j)
    exact .inr ⟨_,_,by omega,h,p.coarse_slice start l h g⟩
end Index
end PathWeaverFormal.Roth.Restart
