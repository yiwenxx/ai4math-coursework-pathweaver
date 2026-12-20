import PathWeaverFormal.Ranked.Face

/-!
A central layer in a nearly balanced cube. The spare s coordinates
will be filled only after the lower answer has been fixed.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

noncomputable def weight (x : Row n) := cnt (ind n) (fun i => x i=true)
noncomputable def layer (n j : Nat) := pick (signs n) (fun x => weight x=j)
noncomputable def coeff (n j : Nat) := (layer n j).length

theorem weight_le (x : Row n) : weight x≤n :=
  Nat.le_trans (cnt_le ..) (Nat.le_of_eq (ind_len _))

theorem weight_cons (a : Bool) (x : Row n) :
    weight (n:=n+1) (Fin.cases a x)=weight x + if a then 1 else 0 := by
  unfold weight ind
  rw [List.finRange_succ,cnt_cons,cnt_map]
  cases a <;> simp

theorem coeff_next (n j : Nat) :
    coeff (n+1) j = cnt (signs n) (fun x => weight x=j) +
      cnt (signs n) (fun x => weight x+1=j) := by
  unfold coeff layer signs
  rw [length_pick,samples,List.flatMap_cons,List.flatMap_cons,cnt_append,cnt_append,
    cnt_map,cnt_map]
  simp only [weight_cons,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
  rfl

theorem coeff_zero (n : Nat) : coeff n 0=1 := by
  induction n with
  | zero => simp [coeff,layer,weight,signs,ind,samples,pick,cnt]
  | succ n ih =>
    rw [coeff_next]
    have a : cnt (signs n) (fun x => weight x+1=0)=0 := by simp [cnt_const]
    exact (by rw [a,Nat.add_zero];exact ih)

theorem pascal (n j : Nat) :
    coeff (n+1) (j+1)=coeff n (j+1)+coeff n j := by
  rw [coeff_next];simp only [Nat.succ.injEq];rfl

theorem increment (n j : Nat) : (n+1)*coeff n j=(j+1)*coeff (n+1) (j+1) := by
  induction n generalizing j with
  | zero =>
    have z (k : Nat) : coeff 0 (k+1)=0 := by
      unfold coeff layer
      rw [length_pick,cnt_congr _ (Q:=fun _ => False) (fun x _ => by
        have t := weight_le x;exact iff_false_intro (by omega)),cnt_const,ite_false]
    cases j with
    | zero => rw [pascal,coeff_zero,z]
    | succ j => rw [pascal,z,z];simp
  | succ n ih =>
    cases j with
    | zero =>
      have := ih 0
      rw [coeff_zero] at this
      rw [pascal,coeff_zero]
      omega
    | succ j =>
      have h := ih (j+1)
      have u := ih j
      rw [pascal (n+1),pascal n j]
      rw [pascal n j] at u
      grind

theorem ratio (n j : Nat) :
    n*coeff n j=(j+1)*coeff n (j+1)+j*coeff n j := by
  have h := increment n j
  rw [pascal] at h
  grind

theorem peak (n j : Nat) : coeff n j≤coeff n (n/2) := by
  have up (a b : Nat) (h : a≤b) (p : 2*b≤n) : coeff n a ≤ coeff n b := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step b h ih =>
      apply Nat.le_trans (ih (by omega))
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos b : 0<b+1)
      have t := Nat.mul_le_mul_right (coeff n b) (by omega : b+1+b≤n)
      rw [Nat.add_mul,ratio] at t
      exact Nat.le_of_add_le_add_right t
  have down (a b : Nat) (h : a≤b) (p : n≤2*a+1) : coeff n b ≤ coeff n a := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step b h ih =>
      apply Nat.le_trans _ ih
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos b : 0<b+1)
      have k : a ≤ b := h
      have t := Nat.mul_le_mul_right (coeff n b) (by omega : n≤b+1+b)
      rw [Nat.add_mul,ratio] at t
      exact Nat.le_of_add_le_add_right t
  rcases Nat.le_total j (n/2) with h|h
  · exact up _ _ h (by omega)
  · exact down _ _ h (by omega)

theorem central (n : Nat) : 2^n ≤ (n+1)*coeff n (n/2) := by
  have h := cnt_union (signs n) (List.range (n+1)) (fun i x => weight x=i)
    (a:=1) (b:=coeff n (n/2))
    (fun i _ => by rw [Nat.one_mul];exact peak n i)
  rw [cnt_yes _ (fun x _ => ⟨weight x,List.mem_range.mpr (Nat.lt_succ_of_le (weight_le _)),rfl⟩),
    Nat.one_mul,sign_len,List.length_range] at h
  exact h

variable {g : Nat}

theorem substantial (p : 0<g) (ps : 0<s) (size : n=2*g+s) (small : 2*s*s≤g) :
    2^n ≤ (n+1)*(2*coeff n g) := by
  have adj (a : Nat) (h : g≤a) : g*coeff n (a+1) ≤ (g+s)*coeff n a := by
    have u := Nat.mul_le_mul_right (coeff n (a+1)) (by omega : g≤a+1)
    have v := Nat.mul_le_mul_right (coeff n a) h
    have w := ratio n a
    have j := congrArg (· * coeff n a) (show n=g+(g+s) by omega)
    rw [Nat.add_mul] at j
    omega
  have chain (b : Nat) :
      g^b*coeff n (g+b) ≤ (g+s)^b*coeff n g := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.pow_succ,Nat.mul_assoc,←Nat.add_assoc,Nat.pow_succ']
      apply Nat.le_trans (Nat.mul_le_mul_left _ (adj _ (by omega)))
      rw [Nat.mul_left_comm,Nat.mul_assoc (g+s) ((g+s)^b)]
      exact Nat.mul_le_mul_left _ ih
  have grow (b : Nat) (h : b≤s) : s*(g+s)^b ≤ (s+b)*g^b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
      rw [Nat.mul_right_comm,Nat.mul_comm (g^b),← Nat.mul_assoc,Nat.mul_add,
        show s+(b+1)=(s+b)+1 by omega,Nat.succ_mul]
      have v := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : s+b≤2*s)) small
      exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_trans (central _)
  apply Nat.mul_le_mul_left
  let b := n/2-g
  have a : b≤s := by unfold b;omega
  have c : (g+s)^b≤2*g^b := by
    apply Nat.le_of_mul_le_mul_left _ ps
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (grow b a) (Nat.mul_le_mul_right _ (by omega))
  rw [show n/2=g+b by unfold b;omega]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos p (n:=b))
  exact Nat.le_trans (chain b) (Nat.le_trans (Nat.mul_le_mul_right _ c)
    (Nat.le_of_eq (by ac_rfl)))

end PathWeaverFormal.Ranked
