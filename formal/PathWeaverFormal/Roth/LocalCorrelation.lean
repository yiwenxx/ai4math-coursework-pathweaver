import PathWeaverFormal.Roth.HighMoment
import PathWeaverFormal.Roth.Part

/-!
The convolution deficit at twice a member of a progression-free set and
comparison of the balanced autocorrelation with the original one.
-/
namespace PathWeaverFormal.Roth
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n L : Nat} [NeZero n] {A B E : Part n} {d : G n}

def Free (A : Part n) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+y=z+z → x=z

def F (A B : Part n) (d : G n) := B.size*corr A.mu d
def balanced (A E : Part n) (t : G n) := A.mu t-E.mu t

omit [NeZero n] in
theorem F_nonneg (A B : Part n) (d : G n) : 0≤F A B d :=
  R.mul0 B.s0 (sm.nonneg (fun _ _ => R.mul0 (A.mu0 _) (A.mu0 _)))

omit [NeZero n] in
theorem corr_le (A : Part n) (d : G n) : corr A.mu d ≤ A.wt := by
  unfold corr
  rw [A.integral]
  exact Part.avg_hi (fun _ _ => A.mu_le _)

omit [NeZero n] in
theorem F_le (A B : Part n) (d : G n) : F A B d≤B.size*A.wt :=
  R.mulL (corr_le A d) B.s0

theorem conv_comm (f g : G n → Real) (d : G n) : conv f g d=conv g f d := by
  unfold conv
  rw [← sm.flip d (fun x => f x*g (d-x))]
  exact sm.eq (fun _ _ => by rw [show ∀ t : G n, d-(d-t)=t from
    (by intro;grind only),CommRing.mul_comm])

omit [NeZero n] in
private theorem mixed (sub : ∀ x ∈ A, d-x ∈ E) :
    conv A.mu E.mu d=E.wt := by
  unfold conv
  rw [A.integral]
  exact (Part.avg_eq (g := fun _ => E.wt) (fun x hx => Part.mem_mu (sub x hx))).trans
    (A.avg_const _)

theorem conv_deficit (free : Free A) (hit : ∃ z ∈ A, d=z+z) :
    conv A.mu A.mu d=A.wt*A.wt := by
  obtain ⟨z,hz,rfl⟩ := hit
  unfold conv whole
  rw [sm.single (List.nodup_finRange _) (List.mem_finRange z)]
  · rw [show z+z-z=z by grind only,Part.mem_mu hz]
  · intro t _ ne
    by_cases h : t ∈ A
    · have out : z+z-t ∉ A := fun l => ne (free _ h _ l _ hz (by grind only))
      rw [Part.out_mu out,Semiring.mul_zero]
    · rw [Part.out_mu h,Semiring.zero_mul]

omit [NeZero n] in
private theorem expand (f g : G n → Real) (d : G n) :
    conv (fun i => f i-g i) (fun i => f i-g i) d =
      conv f f d - conv f g d - conv g f d + conv g g d := by
  unfold conv whole
  rw [← sm.sub,← sm.sub,← sm.add]
  exact sm.eq (fun _ _ => by grind only)

theorem conv_small (free : Free A) (hit : ∃ z ∈ A, d=z+z)
    (sub : ∀ x ∈ A, d-x ∈ E)
    (large : 16*B.size≤A.size*A.size)
    (close : 15*E.size≤16*B.size) :
    B.size * conv (balanced A E) (balanced A E) d ≤ -7/8 := by
  have e : conv E.mu E.mu d≤E.wt := by
    unfold conv
    rw [E.integral]
    exact Part.avg_hi (fun _ _ => E.mu_le _)
  have u := R.mulL e B.s0
  have l : 15≤16*(B.size*E.wt) := by
    have h := R.mulR close E.w0
    rw [Semiring.mul_assoc,E.sw,Semiring.mul_one,Semiring.mul_assoc] at h
    exact h
  have b : 16*B.size*(A.wt*A.wt)≤1 := by
    apply le_trans (R.mulR large (R.mul0 A.w0 A.w0))
    rw [show A.size*A.size*(A.wt*A.wt)=(A.size*A.wt)*(A.size*A.wt) by grind only,
      A.sw,Semiring.mul_one]
    exact le_refl _
  unfold balanced
  rw [expand,conv_deficit free hit,conv_comm E.mu A.mu,mixed sub]
  grind only

private theorem corr_balance (plus : ∀ x ∈ A, x+d ∈ E)
    (minus : ∀ x ∈ A, x-d ∈ E) :
    corr (balanced A E) d = corr A.mu d - 2*E.wt + corr E.mu d := by
  have l : whole (fun i => A.mu i*E.mu (i-d)) = E.wt := by
    rw [A.integral]
    exact (Part.avg_eq (g := fun _ => E.wt) (fun x hx => Part.mem_mu (minus _ hx))).trans
      (A.avg_const _)
  have r : whole (fun i => E.mu i*A.mu (i-d)) = E.wt := by
    rw [← sm.shift d]
    have eq : ∀ x : G n, x+d-d=x := by intro;grind only
    simp only [eq,CommRing.mul_comm (E.mu _) (A.mu _)]
    rw [A.integral]
    exact (Part.avg_eq (g := fun _ => E.wt) (fun x hx => Part.mem_mu (plus _ hx))).trans
      (A.avg_const _)
  have mix : 2*E.wt=whole (fun i => A.mu i*E.mu (i-d)) +
      whole (fun i => E.mu i*A.mu (i-d)) := by rw [l,r];grind only
  rw [mix]
  unfold balanced corr whole
  rw [← sm.add,← sm.sub,← sm.add]
  exact sm.eq (fun _ _ => by grind only)

theorem corr_close (ab : A ⊆ B) (be : B ⊆ E)
    (plus : ∀ x ∈ B, x+d ∈ E) (minus : ∀ x ∈ B, x-d ∈ E)
    (close : 15*E.size≤16*B.size) :
    -F A B d-1/8 ≤ 1+B.size*corr (balanced A E) d ∧
    1+B.size*corr (balanced A E) d ≤ F A B d+1/8 := by
  have pos := F_nonneg A B d
  have up := R.mulL (corr_le E d) B.s0
  have cap : 15≤16*(B.size*E.wt) := by
    have h := R.mulR close E.w0
    rw [Semiring.mul_assoc,E.sw,Semiring.mul_one,Semiring.mul_assoc] at h
    exact h
  have lower : B.size*(E.wt*E.wt) ≤ corr E.mu d := by
    have part : B.xs ⊆ space n := fun _ _ => List.mem_finRange _
    have le := sm.contained (f := fun i => E.mu i*E.mu (i-d)) part B.nd
      (List.nodup_finRange _) (fun _ _ => R.mul0 (E.mu0 _) (E.mu0 _))
    apply le_trans _ le
    exact sm.above (fun i h => by rw [Part.mem_mu (be h),Part.mem_mu (minus i h)];exact le_refl _)
  have nonneg := R.sq (1-B.size*E.wt)
  have lo := R.mulL lower B.s0
  rw [corr_balance (fun i h => plus i (ab h)) (fun i h => minus i (ab h))]
  unfold F at *
  grind only

theorem initial_moment (p : 0<L) (W D U : Part n) (free : Free A)
    (ab : A ⊆ B) (be : B ⊆ E)
    (large : 16*B.size≤A.size*A.size)
    (close : 15*E.size≤16*B.size)
    (hits : ∀ t ∈ D, ∃ z ∈ A, t=z+z)
    (minus : ∀ t ∈ D, ∀ x ∈ A, t-x ∈ E)
    (around : ∀ x ∈ B, ∀ i ∈ W, ∀ j ∈ W, x+(i-j) ∈ E)
    (inside : ∀ t ∈ D, ∀ i ∈ W, ∀ j ∈ W, t-(i-j) ∈ U)
    (size : U.xs.length≤2^(L+1)*D.xs.length) :
    (5/4:Real)^High.exponent L ≤
      W.avg (fun x => W.avg (fun y => F A B (x-y)^High.exponent L)) := by
  have h := High.local_moment p W.xs D.xs U.xs (balanced A E) (F A B) B.s0 D.nd U.nd
    D.pos size inside (fun t ht => conv_small free (hits _ ht) (minus _ ht) large close)
    (fun i hi j hj => corr_close ab be (fun _ hx => around _ hx _ hi _ hj)
      (fun x hx => by rw [show x-(i-j)=x+(j-i) by grind only];exact around _ hx _ hj _ hi) close)
  apply R.cancelL (R.mulP W.sp W.sp)
  rw [Semiring.mul_assoc W.size W.size (W.avg _),Part.mean,← sm.mul]
  simp only [Part.mean]
  exact h

#print axioms initial_moment
end
end PathWeaverFormal.Roth
