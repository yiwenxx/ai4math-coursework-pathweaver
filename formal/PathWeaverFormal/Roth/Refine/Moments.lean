import PathWeaverFormal.Roth.Refine.Widths

/-! Varying the order of the sift with the probability of a row. -/
namespace PathWeaverFormal.Roth.Restart.Refine
open Lean.Grind Std Classical FiniteTables Cluster 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b l j k d e p v W D A q t a c r T i : Nat} {Z : Nat → Nat}

theorem Bend.small (w : Bend Z A D W d) (pa : 0<A) :
    d+W≤D := Nat.le_trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (Nat.add_pos_left pa _)) _) w.room

theorem Bend.stable (w : Bend Z A D W d) (pa : 0<A)
    (inc : ∀ i j, i≤j → Z i≤Z j) : Z (d+W)=Z d := by
  have := w.height
  have s := w.front 1 (by decide) (by omega)
  rw [Nat.one_mul] at s
  have := inc d (d+W) (by omega)
  omega

theorem square_cut (pw : 0<W) (atop : a≤A)
    (ii : A+i≤15*q) (le : 4294967296*(t*a)*W*A≤4096*(W*((A+i)*(A+i)))) :
    8*t*(a*a)≤q*q := by
  have r := Nat.le_trans (Nat.mul_le_mul_left (4294967296*(t*a)*W) atop)
    (Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul ii ii))))
  rw [show 4294967296*(t*a)*W*a=4294967296*(t*(a*a))*W by ac_rfl,
      show 4096*(W*(15*q*(15*q)))=921600*(q*q)*W by grind only] at r
  have z := Nat.le_of_mul_le_mul_right r pw
  rw [Nat.mul_assoc 8];omega

theorem choose_cut (w : Bend Z A D W d) (pw : 0<W) (pa : 0<a)
    (atop : a≤A) (ha : 524288≤A) (pt : 0<t) (eq : T=4294967296*(t*a)*W)
    (le : T≤d+W) :
    ∃ q r, 65536≤q ∧ 4*q≤Z d ∧ 8*t*(a*a)≤q*q ∧
      r≤D ∧ d+q*W≤D ∧ d+q*W+1≤r+T ∧ Z r+2*q≤Z d ∧ Z (d+q*W)<Z d+q := by
  let q := min (65536*(t*a)) (Z d/4)
  have z := w.height
  have m := Nat.mul_pos pt pa
  have h : 65536≤q := by unfold q;omega
  have lo : 4*q≤Z d := by unfold q;omega
  have e : d+q*W≤D := Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right W (by omega : q≤A+Z d)) d) w.room
  have sq : 8*t*(a*a)≤q*q := by
    by_cases f : 65536*(t*a)≤Z d/4
    · have i : q=65536*(t*a) := Nat.min_eq_left f
      have a' := Nat.le_mul_of_pos_left a pt
      rw [show 8*t*(a*a)=8*(t*a)*a by ac_rfl]
      exact Nat.mul_le_mul (by omega) (by omega)
    · have i : q=Z d/4 := Nat.min_eq_right (by omega)
      have b : T≤D := Nat.le_trans le (w.small (by omega))
      rw [eq] at b
      exact square_cut pw atop (by omega : A+Z d≤15*q)
        (Nat.le_trans (Nat.mul_le_mul_right A b) w.scale)
  let r := d+q*W+1-T
  have f := Nat.mul_le_mul_right W (show q≤65536*(t*a) from Nat.min_le_left _ _)
  rw [Nat.mul_assoc 65536] at f
  rw [Nat.mul_assoc 4294967296] at eq
  have p := Nat.mul_pos m pw
  have u := Nat.le_mul_of_pos_left W m
  have gap : r+64*(q*W)+1<d := by unfold r;omega
  exact ⟨q,r,h,lo,sq,by omega,e,by unfold r;omega,w.back q r lo gap,
    w.front q (by omega) (by omega)⟩

theorem lift_order (sq : 8*t*(a*a)≤q*q) :
    t*((a*a)*v)≤(q/8+1)*(q*v) := by
  have g := Nat.mul_le_mul_right q (show q≤8*(q/8+1) by omega)
  rw [Nat.mul_assoc 8] at g sq
  rw [← Nat.mul_assoc t,← Nat.mul_assoc (q/8+1)]
  exact Nat.mul_le_mul_right _ (by omega)

def weight (l j p : Nat) := 2^(60+(l-p)+64*j)
def band (v p : Nat) := 2^p*2^p*v
def sample (l j p : Nat) := 16*weight l j p

theorem band_zero (v : Nat) : band v 0=v := by simp [band]

theorem layer_eq (cut : p≤l) :
    t*(band v p*weight l j p) = 4294967296*(t*2^p)*(spaceFor l j*v) := by
  have a : 2^p*weight l j p=4294967296*spaceFor l j := by
    simp only [weight,spaceFor,show 4294967296=2^32 by decide,← Nat.pow_add]
    congr 1;omega
  rw [band,show 2^p*2^p*v*weight l j p=2^p*(2^p*weight l j p)*v by ac_rfl,a]
  ac_rfl

theorem enlarge {h : Nat} (room : c+(h*(k*v)+2)≤d+W)
    (big : h*(k*v)≤W) (pq : 1≤q) : c+(h*(k*(q*v))+2)≤d+q*W := by
  have z := Nat.mul_le_mul_left (q-1) big
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at z
  rw [show h*(k*(q*v))=q*(h*(k*v)) by ac_rfl]
  have := Nat.le_mul_of_pos_left W pq
  omega

theorem space_eq (j l v : Nat) : spaceFor l j*v=64*(ht j*(orderK l*v)) := by
  have eq : spaceFor l j=64*(ht j*orderK l) := by
    simp only [ht,spaceFor,orderK,show 64=2^6 by decide,← Nat.pow_add];congr 1;omega
  rw [eq,Nat.mul_assoc,Nat.mul_assoc]

end
end PathWeaverFormal.Roth.Restart.Refine
