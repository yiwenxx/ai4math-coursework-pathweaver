import PathWeaverFormal.Ranked.Bridge

/-!
Numerical choices for a logarithmic fixed-rank obstruction. All
constants are deliberately loose, including the final threshold.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

variable {g p L m q : Nat}

structure Scale (g p s n L : Nat) : Prop where
  digits : 1024*(L+1)≤p
  two : s=2^p
  lower : s^128≤g
  upper : 3*g+2≤s^256
  eq : n=2*g+s

theorem scale_of_large (h : 2^(131072*(L+1)) ≤ g) :
    ∃ p s n, Scale g p s n L := by
  have pg := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h
  let p := g.log2 / 128
  let s := 2^p
  have a : 1024*(L+1)≤p := by
    have u : 131072*(L+1) ≤ g.log2 := (Nat.le_log2 (Nat.ne_of_gt pg)).mpr h
    unfold p;omega
  have b : s^128≤g := by
    unfold s
    rw [←Nat.pow_mul]
    exact (Nat.le_log2 (Nat.ne_of_gt pg)).mp (by unfold p;omega)
  have c : 3*g+2≤s^256 := by
    unfold s
    rw [←Nat.pow_mul]
    have t : 4*2^(g.log2+1) ≤ 2^(p*256) := by
      rw [show 4=2^2 by decide,←Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold p at *;omega)
    have := Nat.lt_log2_self (n:=g)
    omega
  exact ⟨p,s,2*g+s,a,rfl,b,c,rfl⟩

def loss (p L : Nat) := 512*p*(L+1)
def span (L : Nat) := 34*(L+1)
def reserve (L : Nat) := 32*(L+1)

namespace Scale
variable (h : Scale g p s n L)
include h

theorem ps : 2≤s := by
  rw [h.two]
  have := h.digits
  exact Nat.le_trans (Nat.le_refl (2^1)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem space : 8*s*s≤g := by
  apply Nat.le_trans _ h.lower
  have p := h.ps
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left p 3)))
  rw [←Nat.pow_succ,←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem room : s≤g :=
  Nat.le_trans (by simpa using Nat.pow_le_pow_right (show 0<s from Nat.lt_of_lt_of_le (by decide) h.ps) (by decide : 1≤128)) h.lower

theorem width : n≤3*g := by have := h.eq;have := h.room;omega
theorem pn : 0<n := by have := h.eq;have := h.ps;omega
theorem pg : 0<g := by have := h.room;have := h.ps;omega

theorem rate : (s^32)^2 * (4*s) * 16 ≤ n := by
  have p := h.ps
  have a : 4≤s^2 := Nat.pow_le_pow_left p 2
  have b : 16≤s^4 := Nat.pow_le_pow_left p 4
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)) b)
  rw [←Nat.pow_mul,←Nat.pow_succ,←Nat.pow_add,←Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 32*2+3+4≤128))
    (Nat.le_trans h.lower (by have := h.eq;omega))

theorem enough : 2*(2*(2*s)*s^16)*(2*s)^2 ≤ s^32 := by
  have a : 32 ≤ s^5 := Nat.pow_le_pow_left h.ps 5
  rw [Nat.mul_pow]
  apply Nat.le_trans (m:=32*s^19)
  · rw [show 19=16+2+1 by decide,Nat.pow_succ (m:=16+2) (n:=s),Nat.pow_add s 16 2,Nat.pow_two 2,
      show 32=2*2*2*(2*2) by decide]
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans (Nat.mul_le_mul_right _ a)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by have := h.ps;omega) (by decide)

theorem many : 4*(n+1)^L ≤ (s^16)^(reserve L) := by
  have e : n+1≤s^256 := Nat.le_trans (by have := h.width;omega) h.upper
  have a : 4≤s^2 := Nat.pow_le_pow_left h.ps 2
  apply Nat.le_trans (Nat.mul_le_mul a (Nat.pow_le_pow_left e L))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by have := h.ps;omega) (by unfold reserve;omega)

set_option exponentiation.threshold 512 in
theorem charge : (n+1)*2*(3*g)^L≤2^(loss p L) := by
  have e : n+1≤s^256 := Nat.le_trans (by have := h.width;omega) h.upper
  have a : 3*g≤s^256 := Nat.le_trans (by omega) h.upper
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul e h.ps) (Nat.pow_le_pow_left a L))
  rw [← Nat.pow_succ,← Nat.pow_mul,← Nat.pow_add,h.two,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold loss
  rw [Nat.mul_comm 512 p,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)



theorem poly : loss p L+1 ≤ 2^(2*(p/8+3)) := by
  let r := p/8
  have a : p≤2^(r+3) := by
    rw [Nat.pow_add]
    have w := Nat.mul_le_mul_right 8 (show r+1≤2^r from Nat.lt_two_pow_self)
    change p≤2^r*8
    exact Nat.le_trans (by unfold r;omega) w
  have e := h.digits
  have b : loss p L+1 ≤ p*p := by
    unfold loss
    rw [Nat.mul_comm 512 p,Nat.mul_assoc]
    have l := Nat.mul_le_mul_left p (by omega : 512*(L+1)+1≤p)
    rw [Nat.mul_add,Nat.mul_one] at l
    omega
  rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
  exact Nat.le_trans b (Nat.mul_le_mul a a)

theorem fee : loss p L+s+(span L+1)≤4*s := by
  have x := h.digits
  have a : loss p L+1≤s := by
    rw [h.two]
    exact Nat.le_trans h.poly (Nat.pow_le_pow_right (by decide) (by omega))
  have b : p<s := by rw [h.two];exact Nat.lt_two_pow_self
  unfold span
  omega

theorem fit : ((2^(span L+1)+1)*(loss p L+1))*span L + L≤s := by
  have a := h.digits
  have e : span L+2≤p/8 := by unfold span;omega
  have v : 2^(span L+1)+1≤2^(span L+2) := by
    rw [show span L+2=span L+1+1 by omega,Nat.pow_succ _ (span L+1)]
    have := Nat.two_pow_pos (span L+1)
    omega
  have u : span L≤2^(p/8) := Nat.le_trans (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have w := Nat.mul_le_mul (Nat.mul_le_mul v h.poly) u
  rw [← Nat.pow_add,← Nat.pow_add] at w
  have b := Nat.le_trans w (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : span L+2+2*(p/8+3)+p/8 ≤ p-1))
  have c : L≤2^(p-1) := Nat.le_trans (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [h.two,show p=p-1+1 by omega,Nat.pow_succ (n:=2) (m:=p-1)]
  have eq : loss (p-1+1) L=loss p L := by rw [Nat.sub_add_cancel (by omega)]
  rw [eq]
  omega

end Scale

end PathWeaverFormal.Ranked
