import PathWeaverFormal.ShellGeometry

/-!
Elementary even moments of a signed sum. Flipping just one sign gives
a discrete integration-by-parts inequality, including the exact variance.
-/
namespace PathWeaverFormal.SignMoments
open Classical FiniteTables Shell
variable {α β : Type} {D : Nat}

def zs (xs : List α) (f : α → Int) : Int := (xs.map f).sum
theorem zs_cons (xs : List α) (a : α) (f : α → Int) :
    zs (a::xs) f = f a+zs xs f := by simp [zs]

theorem zs_add (xs : List α) (f g : α → Int) :
    zs xs (fun a => f a+g a) = zs xs f + zs xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [zs_cons,zs_cons,zs_cons,ih];omega

theorem zs_mul (xs : List α) (b : Int) (f : α → Int) :
    zs xs (fun a => b*f a)=b*zs xs f := by
  induction xs with
  | nil => simp [zs]
  | cons a xs ih => rw [zs_cons,zs_cons,ih,Int.mul_add]

theorem zs_comm (xs : List α) (ys : List β) (f : α → β → Int) :
    zs xs (fun a => zs ys (f a)) = zs ys (fun b => zs xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    have zero (l : List β) : zs l (fun _ => 0)=0 := by
      induction l <;> simp_all [zs]
    exact (zero ys).symm
  | cons a xs ih => simp only [zs_cons,zs_add,ih]

theorem zs_cast (xs : List α) (f : α → Nat) :
    zs xs (fun a => (f a : Int))=total xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [zs_cons,total_cons,ih,Int.natCast_add]

theorem zs_le (xs : List α) {f g : α → Int} (h : ∀ a, f a≤g a) :
    zs xs f≤zs xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => rw [zs_cons,zs_cons];exact Int.add_le_add (h _) ih

theorem zs_congr {xs : List α} {f g : α → Int} (h : ∀ a ∈ xs, f a=g a) :
    zs xs f=zs xs g := congrArg List.sum (List.map_congr_left h)

def signs (D : Nat) := samples [false,true] D
def term (x : Point D) (v : Fin D → Bool) (i : Fin D) := if v i then x i else -(x i)
def dot (x : Point D) (v : Fin D → Bool) := zs (List.finRange D) (term x v)
def amp (x : Point D) (v : Fin D → Bool) := sq (dot x v)

private def flip (i : Fin D) (v : Fin D → Bool) (j : Fin D) := if i=j then !(v i) else v j

private theorem flip_flip (i : Fin D) (v : Fin D → Bool) : flip i (flip i v)=v := by
  funext j; by_cases h : i=j <;> simp [flip,h]

private theorem flip_perm (i : Fin D) (f : (Fin D → Bool) → Int) :
    zs (signs D) (fun v => f (flip i v))=zs (signs D) f := by
  have nd : (signs D).Nodup := samples_nodup (by simp) _
  have mem (v : Fin D → Bool) : v ∈ signs D :=
    mem_samples.mpr fun j => by cases v j <;> simp
  have p : ((signs D).map (flip i)).Perm (signs D) := by
    apply (List.perm_ext_iff_of_nodup (map_nodup nd ?_) nd).mpr
    · exact fun v => ⟨fun _ => mem v, fun _ =>
        List.mem_map.mpr ⟨flip i v,mem _,flip_flip _ _⟩⟩
    · intro v _ w _ e
      simpa only [flip_flip] using congrArg (flip i) e
  have sum {l l' : List Int} (h : l.Perm l') : l.sum=l'.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ ih jh => exact ih.trans jh
  simpa only [zs,List.map_map,Function.comp_def] using sum (p.map f)

private theorem flip_term (x : Point D) (i : Fin D) (v : Fin D → Bool) :
    term x (flip i v) i = -term x v i := by cases h : v i <;> simp [term,flip,h]

private theorem flip_dot (x : Point D) (i : Fin D) (v : Fin D → Bool) :
    dot x v - dot x (flip i v) = 2*term x v i := by
  have aux (xs : List (Fin D)) (nd : xs.Nodup) :
      zs xs (term x v)-zs xs (term x (flip i v))=if i ∈ xs then 2*term x v i else 0 := by
    induction xs with
    | nil => simp [zs]
    | cons a xs ih =>
      obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
      have h := ih rest
      rw [zs_cons,zs_cons]
      by_cases e : i=a
      · subst a
        simp only [miss,ite_false] at h
        rw [flip_term,ite_eq_left (by simp)]
        omega
      · have eq : term x (flip i v) a=term x v a := by simp [term,flip,e]
        rw [eq]
        simp only [List.mem_cons,e,false_or]
        omega
  simpa [dot] using aux _ (List.nodup_finRange D)

private theorem lip_ordered (a b : Int) (le : b.natAbs≤a.natAbs) (n : Nat) :
    (a^(n+1)-b^(n+1)).natAbs ≤ (n+1)*(a-b).natAbs*a.natAbs^n := by
  induction n with
  | zero => simp [Int.pow_succ]
  | succ n ih =>
    have eq : a^(n+1+1)-b^(n+1+1)=(a^(n+1)-b^(n+1))*a+b^(n+1)*(a-b) := by
      rw [Int.pow_succ a (n+1),Int.pow_succ b (n+1)]; grind only
    rw [eq]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ ih)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le (n+1))))
    rw [Nat.pow_succ a.natAbs n]
    exact Nat.le_of_eq (by grind only)

private theorem lip (a b : Int) (n : Nat) :
    (a^(n+1)-b^(n+1)).natAbs ≤ (n+1)*(a-b).natAbs*(a.natAbs^n+b.natAbs^n) := by
  rcases Nat.le_total b.natAbs a.natAbs with le|le
  · exact Nat.le_trans (lip_ordered a b le n) (Nat.mul_le_mul_left _ (by omega))
  · have h := lip_ordered b a le n
    rw [← Int.natAbs_neg (b^(n+1)-a^(n+1)),← Int.natAbs_neg (b-a),
      Int.neg_sub,Int.neg_sub] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))

private def part (x : Point D) (r : Nat) (i : Fin D) (v : Fin D → Bool) :=
  term x v i * (dot x v)^(2*r+1)

private theorem pair (x : Point D) (r : Nat) (i : Fin D) (v : Fin D → Bool) :
    part x r i v + part x r i (flip i v) ≤
      ((2*(2*r+1)*sq (x i)*(amp x v^r + amp x (flip i v)^r) : Nat) : Int) := by
  unfold part
  rw [flip_term,Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub]
  apply Int.le_trans Int.le_natAbs
  apply Int.ofNat_le.mpr
  rw [Int.natAbs_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (lip _ _ (2*r)))
  have abs : (term x v i).natAbs=(x i).natAbs := by cases h : v i <;> simp [term,h]
  rw [flip_dot,Int.natAbs_mul,abs,Nat.pow_mul,Nat.pow_mul (dot x (flip i v)).natAbs]
  unfold amp sq
  simp only [Nat.pow_two]
  change (x i).natAbs * ((2*r+1)*(2*(x i).natAbs)*_) ≤ _
  exact Nat.le_of_eq (by ac_rfl)

private theorem exact_pair (x : Point D) (i : Fin D) (v : Fin D → Bool) :
    part x 0 i v+part x 0 i (flip i v) = 2*(sq (x i) : Int) := by
  unfold part
  simp only [Nat.mul_zero,Nat.zero_add,Int.pow_succ,Int.pow_zero,Int.one_mul,flip_term]
  rw [Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub,flip_dot,sq_cast]
  cases h : v i <;> simp [term,h] <;> grind only

private theorem collapse (x : Point D) (r : Nat) :
    zs (List.finRange D) (fun i => zs (signs D) (part x r i)) =
      (total (signs D) (fun v => amp x v^(r+1)) : Int) := by
  rw [zs_comm,← zs_cast]
  apply zs_congr
  intro v _
  have e (i) : part x r i v=(dot x v)^(2*r+1)*term x v i := Int.mul_comm _ _
  simp only [e,zs_mul]
  change _ * dot x v = ↑(sq (dot x v)^(r+1))
  rw [Int.natCast_pow,sq_cast,Int.pow_succ,Int.pow_succ,Int.pow_mul]
  simp only [show (dot x v)^2=dot x v*dot x v by grind only]
  ac_rfl

theorem moment (x : Point D) (r : Nat) :
    total (signs D) (fun v => amp x v^(r+1)) ≤
      2*(2*r+1)*norm x*total (signs D) (fun v => amp x v^r) := by
  let Y := total (signs D) (fun v => amp x v^r)
  have row (i : Fin D) :
      zs (signs D) (part x r i) ≤ ((2*(2*r+1)*Y*sq (x i) : Nat) : Int) := by
    have h := zs_le (signs D) (pair x r i)
    rw [zs_add,flip_perm] at h
    simp only [Int.natCast_mul,Int.natCast_add] at h
    rw [zs_mul,zs_add,flip_perm (f := fun v => ((amp x v ^ r : Nat) : Int)),zs_cast] at h
    change _ ≤ _ * ((Y : Int)+Y) at h
    simp only [Int.natCast_mul,Int.natCast_add]
    grind only
  have h := zs_le (List.finRange D) row
  rw [collapse,zs_cast,total_mul] at h
  apply Int.ofNat_le.mp
  apply Int.le_trans h
  exact Int.le_of_eq (by unfold norm Y; rw [Nat.mul_right_comm])

theorem variance (x : Point D) :
    total (signs D) (amp x) = (signs D).length * norm x := by
  have row (i : Fin D) :
      zs (signs D) (part x 0 i) = (((signs D).length*sq (x i) : Nat) : Int) := by
    have h := congrArg (zs (signs D)) (funext (exact_pair x i))
    have e : zs (signs D) (fun _ => 2*(sq (x i) : Int)) =
        2*(((signs D).length*sq (x i) : Nat) : Int) := by
      rw [zs_mul,zs_cast,total_const]
    rw [zs_add,flip_perm,e] at h
    omega
  have h := congrArg (zs (List.finRange D)) (funext row)
  rw [collapse,zs_cast,total_mul] at h
  simp only [Nat.zero_add,Nat.pow_one] at h
  exact Int.ofNat_inj.mp h

theorem enough (x : Point D) (p : 0<norm x) :
    (signs D).length ≤ 64*cnt (signs D) (fun v => norm x≤2*amp x v) := by
  let F v := amp x v
  let V := norm x
  let P v := V≤2*F v
  have step (v) : 64*V*F v ≤ F v^2 + 32*V^2 + (if P v then 1 else 0)*(1024*V^2) := by
    split
    · have := Int.sq_nonneg ((F v : Int)-32*V)
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow]
      grind only
    · rename_i h
      have l := Nat.mul_le_mul_left (32*V) (Nat.le_of_not_ge h)
      grind only
  have add (ys : List (Fin D → Bool)) :
      64*V*total ys F ≤ total ys (fun v => F v^2) + ys.length*(32*V^2) + cnt ys P*(1024*V^2) := by
    induction ys with
    | nil => simp [total,cnt]
    | cons v ys ih =>
      rw [total_cons,total_cons,cnt_cons,List.length_cons,Nat.succ_mul ys.length,
        Nat.add_mul (cnt ys P),Nat.mul_add]
      have h := step v
      by_cases hit : P v <;> simp only [hit,ite_true,ite_false] at h ⊢ <;> omega
  have bound : total (signs D) (fun v => F v^2) ≤ 6*V*((signs D).length*V) := by
    have h := moment x 1
    simp only [Nat.pow_one,variance] at h
    exact h
  have a := add (signs D)
  have e : total (signs D) F=(signs D).length*V := variance x
  rw [e] at a
  change (signs D).length ≤ 64*cnt (signs D) P
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos p (n := 2))
  change (signs D).length*V^2 ≤ 64*cnt (signs D) P*V^2
  grind only

private def shifted (x : Point D) (B j t : Nat) :=
  total (signs D) (fun v => (B+amp x v)^j * amp x v^t)

private theorem recur (x : Point D) (B j t : Nat) :
    shifted x B (j+1) t=B*shifted x B j t+shifted x B j (t+1) := by
  unfold shifted
  rw [← total_mul,← total_add]
  apply congrArg
  funext v
  rw [Nat.pow_succ,Nat.pow_succ]
  grind only

private theorem weighted (x : Point D) (B j t : Nat) :
    B*shifted x B j (t+1) ≤ 4*norm x*((t+1)*B*shifted x B j t + j*shifted x B j (t+1)) := by
  induction j generalizing t with
  | zero =>
    simp only [shifted,Nat.pow_zero,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (moment x t))
    have h := Nat.mul_le_mul_right (B*norm x*total (signs D) (fun v => amp x v^t))
      (by omega : 2*(2*t+1)≤4*(t+1))
    grind only
  | succ j ih =>
    have a := Nat.mul_le_mul_left B (ih t)
    have b := ih (t+1)
    have r := Nat.mul_le_mul_left (4*norm x) (show B*shifted x B j (t+1) ≤
        B*shifted x B j (t+1)+shifted x B j (t+1+1) by omega)
    rw [recur,recur]
    grind only

theorem weighted_power (x : Point D) (B M : Nat) (pos : 0<B) (big : 8*M*norm x≤B) :
    total (signs D) (fun v => (B+amp x v)^M) ≤ (signs D).length*(B+8*norm x)^M := by
  suffices ∀ j, j≤M → shifted x B j 0≤(signs D).length*(B+8*norm x)^j from
    by simpa [shifted] using this M (Nat.le_refl M)
  intro j
  induction j with
  | zero => intro _; simp [shifted,total_const]
  | succ j ih =>
    intro le
    have small : shifted x B j (0+1)≤8*norm x*shifted x B j 0 := by
      have h := weighted x B j 0
      have z := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8
        (by omega : j≤M))) big
      have r := Nat.mul_le_mul_right (shifted x B j (0+1)) z
      apply Nat.le_of_mul_le_mul_left _ pos
      grind only
    rw [recur,Nat.pow_succ]
    apply Nat.le_trans (Nat.add_le_add_left small _)
    rw [← Nat.add_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih (by omega))) (Nat.le_of_eq (by ac_rfl))

#print axioms moment
#print axioms enough
#print axioms weighted_power
end PathWeaverFormal.SignMoments
