import PathWeaverFormal.Roth.Restart.Charges

/-! A smaller radius on the same frequencies gives arbitrary dyadic accuracy by repeated doubling. -/
namespace PathWeaverFormal.Roth.Restart
open Lean.Grind Std Classical FiniteTables Primitive
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b j e : Nat} [NeZero n] {r : Primitive n} {Γ : List (G n)} {Z : Part n}

private theorem double_gap {x k : G n} (h : r.gap k x≤1/1024) :
    3/2*r.gap k x≤r.gap k (x+x) := by
  let z := r.char k x
  have t := C.triangle (z+1) (-(z-1))
  rw [C.mag_neg,show z+1+ -(z-1)=C.ofR (1+1) by rw [C.ofR_add,C.ofR_one];grind only,
    C.mag_ofR (by grind only)] at t
  change (z-1).mag≤_ at h
  have l : 3/2≤(z+1).mag := by grind only
  unfold gap
  rw [r.add,show r.char k x*r.char k x-1=(z+1)*(z-1) by unfold z;grind only,C.mag_mul]
  exact R.mulR l (C.mag_nonneg _)

theorem amplify (k : G n)
    (small : ∀ t, (∀ i ∈ Γ, r.gap i t≤rad e) → r.gap k t≤1/1024)
    (j : Nat) {t : G n}
    (on : ∀ i ∈ Γ, r.gap i t≤rad (e+2*j)) : r.gap k t≤eps j := by
  induction j generalizing t with
  | zero =>
    apply le_trans (small t on)
    have h := cancel 0
    rw [show dy (10+0)=1024 by unfold dy;grind only] at h
    grind only
  | succ j ih =>
    have p (i) (hi : i ∈ Γ) : r.gap i (t+t)≤rad (e+2*j+1) := by
      have := on i hi
      have := r.gap_add i t t
      have := rad.twice (show e+2*j+1+1≤e+2*(j+1) by omega)
      grind only
    have a := double_gap (small t (fun i hi => le_trans (on i hi) (rad.mono (by omega))))
    have v := double_gap (small (t+t) (fun i hi => le_trans (p i hi) (rad.mono (by omega))))
    have w := ih (t:=t+t+(t+t)) (fun i hi => by
      have := p i hi;have := r.gap_add i (t+t) (t+t);have := rad.half (e+2*j)
      grind only)
    have f := next_target j
    unfold outgoing target at f
    have := ep (j+1)
    grind only


theorem extendWithin {d H k f : Nat} (p : Index b j) (T : r.Reg Γ (4*b) e)
    (len : Γ.length≤base b^20) (sub : Z ⊆ T.I) (loss : Loss T.B Z H)
    (pd : 0<d) (pay : limit H d≤k) (safe : k≤base b^20) (fin : e+5*step (4*b)≤f) :
    ∃ (Λ : List (G n)) (D : r.Reg Λ (4*b) f),
      Λ.length≤Γ.length+k ∧ ∀ t∈D.B, ∀ i, r.Spec Z (d:Real) i → r.gap i t≤eps j := by
  have q := scale p.big
  have few := Nat.le_trans (Nat.le_trans pay safe) q.spare
  obtain ⟨V⟩ := q.regular r len (e+2*step (4*b))
  have h : Loss T.E Z (H+1) := by
    rw [Nat.add_comm]
    exact Loss.trans (show Loss T.E T.B 1 from T.twice) loss
  obtain ⟨xs,lt,claim⟩ := r.chang pd h (T.buffer V sub few)
  have l := Nat.le_trans (Nat.le_of_lt lt) pay
  have size : (Γ++xs).length≤2*base b^20 := by rw [List.length_append];omega
  obtain ⟨D⟩ := r.tune (Γ++xs) (4*b) f (q.room size)
  refine ⟨Γ++xs,D,by rw [List.length_append];omega,?_⟩
  intro t ht k sp
  let a := e+4*step (4*b)
  apply amplify (e:=a) (Γ:=Γ++xs) k _ j
  · intro i hi
    exact le_trans (D.inside ht i hi) (rad.mono (by have := p.len;unfold a step at *;omega))
  intro y hy
  apply claim y (rad a) (rad.nn a) _ _ _ k sp
  · have hs := q.sb
    have bound := rad.budget few (show 11+256*(4*b)≤a by unfold a step at *;omega)
    have := rad.cancel 11
    rw [show dy 11=2048 by unfold dy;grind only] at this
    grind only
  · exact fun i hi => hy _ (List.mem_append_right _ hi)
  · apply V.spectrum
    intro i hi
    exact le_trans (hy i (List.mem_append_left _ hi)) (rad.mono (by unfold a;omega))

theorem extend {f : Nat} (p : Index b j) (fast : stopAt b≤j) (T : r.Reg Γ (4*b) e)
    (len : Γ.length≤base b^20) (sub : Z ⊆ T.B) (loss : Loss T.B Z (samplesCost b j))
    (fin : e+5*step (4*b)≤f) :
    ∃ (Λ : List (G n)) (D : r.Reg Λ (4*b) f),
      Λ.length≤Γ.length+charge b*bonus j ∧ Still r Z j D.B :=
  extendWithin p T len (Part.trans sub T.bi) loss (Nat.two_pow_pos _) (bill fast) (temporary p) fin

def delay (b : Nat) := 256*b*step (4*b)

theorem early_time (p : Index b j) :
    Split.scaleAt b e (Split.steps j)+5*step (4*b) ≤ e+delay b := by
  unfold Split.scaleAt delay
  rw [Nat.add_assoc,← Nat.add_mul]
  apply Nat.add_le_add_left
  have := p.len;have := p.big
  exact Nat.mul_le_mul_right _ (by unfold Split.steps;omega)

theorem normal_time (hb : 8≤b) :
    e+3*step (4*b)+5*step (4*b)≤e+delay b := by
  unfold delay
  rw [Nat.add_assoc,← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

end
end PathWeaverFormal.Roth.Restart
