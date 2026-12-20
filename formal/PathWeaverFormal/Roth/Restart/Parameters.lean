import PathWeaverFormal.Roth.Restart.Transmit

/-! Dyadic round parameters. Here b is B₀ of the paper, j decreases from b to zero. -/
namespace PathWeaverFormal.Roth.Restart
variable {b j i s t : Nat}

def base (b : Nat) := 2^(32*b)
def ht (j : Nat) := 2^(64*j)
def window (b j : Nat) := 2^(64*b-32*j)
def span (b j : Nat) := 2^(64*b-35*j)
def portion (b j : Nat) := 2^(128*b-j)
def order (b j : Nat) := 2^(12+64*b-30*j)
def precision (b j : Nat) := 64*order b j
def width (b j : Nat) := 2^(96+64*b+42*j)

def entry (b j : Nat) := 2^40*(3*base b^4+portion b j-ht j^2)
def coarse (b j : Nat) := entry b j+2^28*portion b j
def exit (b j : Nat) := entry b j+2^39*(portion b j+ht j^2)
def ceiling (b : Nat) := 2^44*base b^4
def bonus (j : Nat) := ht (j-1)
def unitCost : Nat := 2^400

structure Index (b j : Nat) : Prop where
  big : 8≤b
  len : j≤b

theorem base_pos (b : Nat) : 0<base b := Nat.two_pow_pos _
theorem ht_pos (j : Nat) : 0<ht j := Nat.two_pow_pos _
theorem span_pos (b j : Nat) : 0<span b j := Nat.two_pow_pos _
theorem window_pos (b j : Nat) : 0<window b j := Nat.two_pow_pos _
theorem portion_pos (b j : Nat) : 0<portion b j := Nat.two_pow_pos _
theorem order_pos (b j : Nat) : 0<order b j := Nat.two_pow_pos _
theorem width_pos (b j : Nat) : 0<width b j := Nat.two_pow_pos _
theorem precision_pos (b j : Nat) : 0<precision b j :=
  Nat.mul_pos (by decide) (order_pos _ _)
theorem width_ge (b j : Nat) : j≤width b j :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem scale (p : 8≤b) : Scale (4*b) (base b) :=
  ⟨by omega,by unfold base;rw [show 8*(4*b)=32*b by omega]⟩

theorem initial_ht (b : Nat) : ht b=base b^2 := by
  simp only [base,ht,← Nat.pow_mul]
  congr 1;omega

theorem cut_small (j : Nat) : cut j ≤ 34*2^j := by
  have := Nat.lt_two_pow_self (n:=j)
  unfold cut
  omega

namespace Index
variable (p : Index b j)
include p

theorem plenty : 2^128 * 2^(12*j) ≤ span b j := by
  have := p.big;have := p.len
  rw [span,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem dense : 2^128 ≤ span b j := Nat.le_trans
  (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) p.plenty
theorem spin : span b j*2^(3*j) = window b j := by
  have := p.len
  rw [span,window,← Nat.pow_add]
  congr 1;omega
theorem area : window b j^2*ht j=base b^4 := by
  have := p.len
  simp only [window,ht,base,← Nat.pow_mul,← Nat.pow_add]
  congr 1;omega
theorem depth : ht j ≤ window b j^2 := by
  have := p.len
  rw [ht,window,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem height : ht j≤base b^2 := by
  rw [← initial_ht]
  exact Nat.pow_le_pow_right (by decide) (by have := p.len;omega)
theorem square : ht j^2≤base b^4 := by
  have h := Nat.pow_le_pow_left p.height 2
  rwa [← Nat.pow_mul] at h
omit p in
theorem slice : portion b j≤base b^4 := by
  rw [portion,base,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
omit p in
theorem full : span b j≤portion b j := by
  rw [span,portion]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem exposure : order b j=2^12*2^(5*j)*span b j := by
  have := p.len
  simp only [order,span,← Nat.pow_add]
  congr 1;omega
theorem precision_eq : precision b j=2^(18+64*b-30*j) := by
  have := p.len
  rw [precision,order,show 64=2^6 by decide,← Nat.pow_add]
  congr 1;omega
theorem wide : 4096*span b j≤order b j := by
  rw [p.exposure]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
theorem entry_lower : 2^41*base b^4 ≤ entry b j := by
  have := p.square
  unfold entry
  omega
omit p in
theorem entry_upper : entry b j ≤ 2^42*base b^4 := by
  have := slice (b := b) (j := j)
  unfold entry
  omega
omit p in
theorem coarse_exit : coarse b j+1024*ht j*(ht j+2) ≤ exit b j := by
  have h := Nat.le_self_pow (by decide : 2≠0) (ht j)
  unfold coarse exit
  rw [Nat.mul_assoc 1024,Nat.mul_add,← Nat.pow_two]
  omega
theorem exit_upper : exit b j ≤ ceiling b := by
  have := entry_upper (b:=b) (j:=j)
  have := slice (b := b) (j := j)
  have := p.square
  unfold exit ceiling
  omega
theorem carry (pos : 0<j) : exit b j≤entry b (j-1) := by
  have := p.len
  have e : 2*portion b j=portion b (j-1) := by
    rw [portion,portion,← Nat.pow_succ']
    congr 1;omega
  have h : 2*ht (j-1)^2≤ht j^2 := by
    simp only [ht,← Nat.pow_mul,← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := p.square
  unfold exit entry
  omega
theorem time : (ceiling b+1)*(ht j*precision b j)<base b^12 := by
  have z := p.len; have v := p.big
  have u : ceiling b+1 ≤ 2^45*base b^4 := by
    have := Nat.pow_pos (n:=4) (base_pos b)
    unfold ceiling;omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ u)
  rw [p.precision_eq]
  simp only [base,ht,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)
end Index
end PathWeaverFormal.Roth.Restart
