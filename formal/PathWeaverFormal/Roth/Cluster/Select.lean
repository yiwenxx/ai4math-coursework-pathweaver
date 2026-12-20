import PathWeaverFormal.Roth.Cluster.Width

/-! A single energy level with forward room and backward control. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables Shell
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

namespace Width
variable {f Z : Nat → Nat} {n k E A D R : Nat}

theorem select (inc : ∀ i j, i≤j → f i≤f j) (start : f 0=0)
    (size : n≤2^k) (budget : A*(n*R)+(k+1)*f n < A*(f n-E)) :
    ∃ i, i<n ∧ E<f (i+1) ∧ R<f (i+1)-f i ∧
      ∀ j, j≤i → f i-f j ≤ 2*(i-j)*A*(f (i+1)-f i) := by
  let C := 2^k*A
  suffices ∃ i, i<n ∧ E<f (i+1) ∧ R<f (i+1)-f i ∧
      back f k i≤C*(f (i+1)-f i) by
    obtain ⟨i,l,h,t,s⟩ := this
    refine ⟨i,l,h,t,fun j u => ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    apply Nat.le_trans (back_bound inc u (by omega))
    apply Nat.le_trans (Nat.mul_le_mul_left _ s)
    exact Nat.le_of_eq (by unfold C;ac_rfl)
  apply Classical.byContradiction
  intro no
  have bound (m) (l : m≤n) : C*(f m-E)≤C*(m*R)+total (List.range m) (back f k) := by
    induction m with
    | zero => simp [start]
    | succ m ih =>
      have s := ih (by omega)
      have u : C*(f (m+1)-E)≤C*(f m-E)+C*R+back f k m := by
        by_cases e : f (m+1)≤E
        · rw [Nat.sub_eq_zero_of_le e,Nat.mul_zero];exact Nat.zero_le _
        have w := Nat.mul_le_mul_left C
          (show f (m+1)-E≤(f m-E)+(f (m+1)-f m) by omega)
        rw [Nat.mul_add] at w
        by_cases r : f (m+1)-f m≤R
        · have := Nat.mul_le_mul_left C r;omega
        have t : ¬back f k m≤C*(f (m+1)-f m) :=
          fun g => no ⟨m,l,by omega,by omega,g⟩
        omega
      rw [tick,Nat.succ_mul,Nat.mul_add]
      omega
  have a := bound n (Nat.le_refl _)
  have b := back_sum inc k n
  have q := Nat.mul_lt_mul_of_pos_left budget (Nat.two_pow_pos k)
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (2^k) A (f n-E),
    show 2^k*((k+1)*f n)=(k+1)*2^k*f n by ac_rfl] at q
  unfold C at a
  omega

/-- The inverse of a bounded record is defined through a finite search.
Unreached levels have position D+1. -/
theorem inverse (Z : Nat → Nat) (inc : ∀ i j, i≤j → Z i≤Z j) (D : Nat) :
    ∃ f : Nat → Nat, f 0=0 ∧ (∀ i j, i≤j → f i≤f j) ∧
      (∀ i, f i≤D+1) ∧ ∀ i d, d≤D → (f i≤d ↔ i≤Z d) := by
  have first (i n : Nat) : ∃ v, v≤n+1 ∧ ∀ d, d≤n → (v≤d ↔ i≤Z d) := by
    induction n with
    | zero =>
      by_cases a : i≤Z 0
      · exact ⟨0,by omega,fun d h => by rw [show d=0 by omega];omega⟩
      · exact ⟨1,by omega,fun d h => by rw [show d=0 by omega];omega⟩
    | succ n ih =>
      obtain ⟨v,u,g⟩ := ih
      by_cases a : i≤Z (n+1)
      · refine ⟨v,by omega,fun d h => ?_⟩
        by_cases e : d=n+1
        · rw [e];omega
        exact g _ (by omega)
      · refine ⟨n+2,by omega,fun d h => ?_⟩
        have := inc _ _ h;omega
  let f (i) := choose (first i D)
  have l (i) : f i≤D+1 := (choose_spec (first i D)).1
  have r (i d) (h : d≤D) : f i≤d ↔ i≤Z d := (choose_spec (first i D)).2 d h
  refine ⟨f,Nat.eq_zero_of_le_zero ((r _ 0 (Nat.zero_le _)).mpr (Nat.zero_le _)),?_,l,r⟩
  intro i j h
  by_cases a : f j≤D
  · exact (r _ _ a).mpr (Nat.le_trans h ((r _ _ a).mp (Nat.le_refl _)))
  · have := l i;omega

end Width


structure Window (Z : Nat → Nat) (E D S V K U d e v : Nat) : Prop where
  start : Z E≤Z d
  cap : e≤D
  high : V≤v
  wide : d+S*v≤e
  stable : Z e=Z d
  slope : ∀ t, 0<t → e+1 ≤ t*(v*U) ∨
    ∃ s, s≤e ∧ e+1≤s+t*(v*U) ∧ Z s+16*K*t≤Z d

variable {Z : Nat → Nat} {E D k n K A S V U : Nat}

theorem window (inc : ∀ i j, i≤j → Z i≤Z j)
    (lim : Z D<n) (size : n≤2^k) (pos : 0<S) (pv : 0<V)
    (pk : 0<K) (pa : 0<A) (u : 128*K*A*S≤U)
    (budget : A*(n*(S*V))+(k+1)*(D+1) < A*(D+1-E)) :
    ∃ d e v, Window Z E D S V K U d e v := by
  obtain ⟨f,zero,up,b,atD⟩ := Width.inverse Z inc D
  have top : f n=D+1 := by
    have := atD n D (Nat.le_refl _)
    have := b n
    omega
  rw [← top] at budget
  obtain ⟨i,l,old,long,back⟩ := Width.select up zero size budget
  let w := f (i+1)-f i
  let v := (w-1)/S
  let d := f i
  let e := f (i+1)-1
  have wide : S*v≤w-1 := Nat.mul_div_le _ _
  have high : V≤v := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm];unfold w;omega)
  have wle : w≤2*(S*v) := by
    have t : w-1<S*(v+1) := Nat.lt_mul_div_succ _ pos
    rw [Nat.mul_succ] at t
    have := Nat.le_mul_of_pos_right S (by omega : 0<v)
    omega
  have cap : e≤D := by have := b (i+1);unfold e;omega
  have eq : e+1=d+w := by unfold e d w;omega
  have posw : 0<w := Nat.lt_of_le_of_lt (Nat.zero_le _) long
  have cur : Z d=i ∧ Z e=i := by
    have lo := (atD i d (by omega)).mp (Nat.le_refl _)
    have hi := atD (i+1) e cap
    have := inc d e (by omega)
    unfold e at *;omega
  refine ⟨d,e,v,⟨by have := inc E e (by unfold e;omega);omega,cap,high,by omega,
    cur.2.trans cur.1.symm,?_⟩⟩
  intro t pt
  let j := i-16*K*t
  have ji : j≤i := Nat.sub_le ..
  have g := back j ji
  have c : e+1+1≤f j+t*(v*U) := by
    let Q := t*K*A
    have pq : 0<Q := Nat.mul_pos (Nat.mul_pos pt pk) pa
    have x : d-f j≤32*Q*w := by
      apply Nat.le_trans g
      apply Nat.le_trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_right A
        (Nat.mul_le_mul_left 2 (show i-j≤16*K*t by unfold j;omega))))
      exact Nat.le_of_eq (by unfold Q;grind only)
    have z := Nat.mul_le_mul_left (64*Q) wle
    have sm := Nat.le_mul_of_pos_left w pq
    rw [Nat.mul_assoc 64 Q] at z
    rw [Nat.mul_assoc 32 Q] at x
    have le : 64*Q*(2*(S*v))≤t*(v*U) := by
      apply Nat.le_trans _ (Nat.mul_le_mul_left t (Nat.mul_le_mul_left v u))
      exact Nat.le_of_eq (by unfold Q;grind only)
    omega
  by_cases z : f j=0
  · left;omega
  · right
    have a : f j≤d := up _ _ ji
    have m : 0<j := by apply Nat.pos_of_ne_zero; intro h; apply z; rw [h,zero]
    have := atD j (f j-1) (by omega)
    refine ⟨f j-1,by omega,by omega,?_⟩
    unfold j at *;omega

end
end PathWeaverFormal.Roth.Restart.Cluster
