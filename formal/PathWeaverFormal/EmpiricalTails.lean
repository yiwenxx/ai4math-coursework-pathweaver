import PathWeaverFormal.ProjectionTails

/-!
Uniform empirical tests, with all counts kept over the original finite
sample space. The light levels pay for the logarithm of their size.
-/
namespace PathWeaverFormal.Empirical
open Classical FiniteTables Shell ProjectionTails
variable {α β : Type} {m t j u : Nat}

def allowance (u : Nat) := 4096*u
def observations (u : Nat) := 4096*allowance u

def accepted (P : α → Prop) (v : Fin (observations u) → α) :=
  successes v (fun a => ¬P a) ≤ allowance u

private theorem gen (ys : List α) (P : α → Prop) (D : Nat) (h : 1≤D) (m : Nat) :
    D^m*cnt (samples ys m) (fun v => successes v (fun a => ¬P a) ≤ t) ≤
      D^t*(cnt ys (fun a => ¬P a)+D*cnt ys P)^m := by
  let w y := if P y then D else 1
  let W (v : Fin m → α) := prod (List.finRange m) (fun i => w (v i))
  have sum (xs : List α) : total xs w=cnt xs (fun a => ¬P a)+D*cnt xs P := by
    induction xs with
    | nil => simp [total,cnt]
    | cons x xs ih =>
      rw [total_cons,ih,cnt_cons,cnt_cons,Nat.mul_add]
      by_cases b : P x <;> simp [w,b] <;> omega
  have split (v : Fin m → α) (is : List (Fin m)) :
      D^is.length = D^cnt is (fun i => ¬P (v i))*prod is (fun i => w (v i)) := by
    induction is with
    | nil => simp [cnt,prod]
    | cons i is ih =>
      rw [List.length_cons,Nat.pow_succ,cnt_cons,Nat.pow_add,prod_cons,ih]
      by_cases hp : P (v i) <;> simp [w,hp] <;> ac_rfl
  have mass (v : Fin m → α) (lim : successes v (fun a => ¬P a) ≤ t) :
      D^m ≤ D^t*W v := by
    have eq := split v (List.finRange m)
    rw [List.length_finRange] at eq
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h lim)
  apply Nat.le_trans (markov (samples ys m) _ (fun v => D^t*W v) mass)
  rw [total_mul,show total (samples ys m) W=(total ys w)^m from independent ys w m,sum]
  exact Nat.le_refl _

variable {r : Nat}

def trialsAt (r u : Nat) := 4096*2^r*allowance u

def acceptedAt (r : Nat) (P : α → Prop) (v : Fin (trialsAt r u) → α) :=
  successes v (fun a => ¬P a) ≤ allowance u

private theorem near (ys : List α) (P : α → Prop) (bad : ys.length≤1024*2^r*cnt ys (fun a => ¬P a)) :
    2^allowance u * cnt (samples ys (trialsAt r u)) (acceptedAt r (u := u) P) ≤
      (samples ys (trialsAt r u)).length := by
  let B := cnt ys (fun a => ¬P a)+2*cnt ys P
  have eq : B+cnt ys (fun a => ¬P a)=2*ys.length := by
    have := cnt_neg ys P
    unfold B
    omega
  rw [Nat.mul_assoc] at bad
  have cut := half (x := B) (y := cnt ys (fun a => ¬P a)) (show 0<2048*2^r from Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by rw [Nat.mul_assoc];omega)
  rw [eq] at cut
  have lim := Nat.pow_le_pow_left cut (2*allowance u)
  have size : trialsAt r u=2048*2^r*(2*allowance u) := by unfold trialsAt; grind only
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← size,Nat.mul_pow 2 ys.length] at lim
  have a := gen (t := allowance u) ys P 2 (by decide) (trialsAt r u)
  rw [length_samples]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (trialsAt r u))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.two_mul]
  exact lim

private theorem far (ys : List α) (P : α → Prop)
    (j : Nat) (light : 2^(j+2)*cnt ys P≤ys.length) :
    2^((j+3)*allowance u) * cnt (samples ys (trialsAt r u)) (acceptedAt r (u := u) P) ≤
      (samples ys (trialsAt r u)).length := by
  have step := gen (t := allowance u) ys P (2^(j+2)) (Nat.two_pow_pos _) (trialsAt r u)
  have b := cnt_le ys (fun a => ¬P a)
  have h := Nat.le_trans step (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by omega : cnt ys (fun a => ¬P a)+2^(j+2)*cnt ys P ≤ 2*ys.length) _))
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_pow 2 ys.length,← Nat.mul_assoc,← Nat.pow_add] at h
  let k := (j+2)*allowance u+trialsAt r u
  have room : k+(j+3)*allowance u ≤ (j+2)*trialsAt r u := by
    have lo : 4096*allowance u ≤ trialsAt r u := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have hi := Nat.mul_le_mul_left j lo
    unfold k
    rw [Nat.mul_left_comm j 4096] at hi
    rw [Nat.add_mul j 2,Nat.add_mul j 3,Nat.add_mul j 2]
    omega
  rw [length_samples]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  rw [← Nat.mul_assoc,← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) room)) h

/-- Each layer j costs at most 2^(-j*(u+14+r)) of all sample tuples. -/
theorem rareAt (hr : r≤u) (hu : 0<u) (ys : List α) (P : α → Prop) (hj : 0<j)
    (bad : ys.length≤1024*2^r*cnt ys (fun a => ¬P a))
    (light : 2^(j-1)*cnt ys P≤ys.length) :
    2^(j*(u+14+r)) * cnt (samples ys (trialsAt r u)) (acceptedAt r (u := u) P) ≤
      (samples ys (trialsAt r u)).length := by
  by_cases small : j≤2
  · apply Nat.le_trans _ (near ys P bad)
    have le := Nat.mul_le_mul_right (u+14+r) small
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold allowance;omega))
  obtain ⟨a,e⟩ := Nat.le.dest (show 3≤j by omega)
  rw [Nat.add_comm] at e
  subst j
  rw [show a+3-1=a+2 by omega] at light
  apply Nat.le_trans _ (far ys P a light)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by unfold allowance;omega)))

/-- Each layer j costs at most 2^(-j*(u+14)) of all sample tuples. -/
theorem rare (hu : 0<u) (ys : List α) (P : α → Prop) (hj : 0<j)
    (bad : ys.length≤1024*cnt ys (fun a => ¬P a))
    (light : 2^(j-1)*cnt ys P≤ys.length) :
    2^(j*(u+14)) * cnt (samples ys (observations u)) (accepted (u := u) P) ≤
      (samples ys (observations u)).length := by
  exact rareAt (r := 0) (Nat.zero_le _) hu ys P hj bad light

#print axioms rare
end PathWeaverFormal.Empirical
