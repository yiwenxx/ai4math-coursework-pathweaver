import PathWeaverFormal.UniformProjection
import PathWeaverFormal.ShellTransfer
import PathWeaverFormal.BlockSelector

/-!
Group the sign projection into m blocks of length n. Many blocks have
squared displacement in a common interval [2^z, 2^40 * 2^z].
-/
namespace PathWeaverFormal.Spread
open Classical FiniteTables Shell SignMoments ProjectionTails UniformProjection
open DigitPalette MirrorDigitTransfer
variable {m n s D p N : Nat}

def rows (y : Point (m*n)) (i : Fin m) (j : Fin n) := y (join i j)

private def indices (n : Nat) (xs : List (Fin m)) :=
  xs.flatMap (fun i => (List.finRange n).map (join i))

private theorem order (m n : Nat) :
    (List.finRange (m*n)).Perm (indices n (List.finRange m)) := by
  have nd (xs : List (Fin m)) (dist : xs.Nodup) : (indices n xs).Nodup := by
    induction xs with
    | nil => simp [indices]
    | cons x xs ih =>
      obtain ⟨miss,rest⟩ := List.nodup_cons.mp dist
      unfold indices at *
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨map_nodup (List.nodup_finRange _) (fun _ _ _ _ e => (join_inj e).2),ih rest,?_⟩
      intro a ha b hb e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hb
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact miss ((join_inj e).1.symm ▸ hy)
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (nd _ (List.nodup_finRange _))).mpr
  intro x
  refine ⟨fun _ => ?_,fun _ => by simp⟩
  have hn : 0<n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.isLt)
  let b : Fin m := ⟨x.val/n,(Nat.div_lt_iff_lt_mul hn).mpr x.isLt⟩
  let j : Fin n := ⟨x.val%n,Nat.mod_lt _ hn⟩
  refine List.mem_flatMap.mpr ⟨b,by simp,List.mem_map.mpr ⟨j,by simp,Fin.ext ?_⟩⟩
  change x.val%n+x.val/n*n=x.val
  rw [Nat.mul_comm (x.val/n) n,Nat.mod_add_div]

private theorem split_sum (m n : Nat) (f : Fin (m*n) → Nat) :
    total (List.finRange (m*n)) f =
      total (List.finRange m) (fun i => total (List.finRange n) (fun j => f (join i j))) := by
  have perm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ ih jh => exact ih.trans jh
  apply Eq.trans (perm ((order m n).map f))
  generalize List.finRange m = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total_cons,← ih]
    simp [indices,total,Function.comp_def]

private theorem cnt_total {α : Type} (xs : List α) (P : α → Prop) :
    cnt xs P=total xs (fun i => if P i then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [cnt_cons,total_cons,ih]
    by_cases h : P i <;> simp [h] <;> omega

private theorem grouping (y : Point (m*n)) (V : Nat) :
    cnt (List.finRange (m*n)) (fun i => V≤128*sq (y i)) =
    total (List.finRange m) (fun i => cnt (List.finRange n)
      (fun j => V≤128*sq (rows y i j))) := by
  rw [cnt_total,split_sum]
  apply congrArg
  funext i
  exact (cnt_total _ _).symm

private theorem enough_blocks (y : Point (m*n)) {V : Nat} (pos : 0<V) (hn : 0<n)
    (many : m*n≤512*cnt (List.finRange (m*n)) (fun i => V≤128*sq (y i))) :
    m≤1024*cnt (List.finRange m) (fun i => n*V≤131072*norm (rows y i)) := by
  let P (i : Fin m) := n*V≤131072*norm (rows y i)
  let mass (i : Fin m) := cnt (List.finRange n) (fun j => V≤128*sq (rows y i j))
  have cold (i) (h : ¬ P i) : 1024*mass i ≤ n := by
    have le := markov (List.finRange n) (fun j => V≤128*sq (rows y i j))
      (fun j => 128*sq (rows y i j)) (B := V) (fun _ a => a)
    rw [total_mul] at le
    change V*mass i ≤ 128*norm (rows y i) at le
    apply Nat.le_of_mul_le_mul_right _ pos
    unfold P at h
    rw [Nat.mul_assoc,Nat.mul_comm (mass i)]
    omega
  have upper (xs : List (Fin m)) :
      1024*total xs mass ≤ xs.length*n+1024*cnt xs P*n := by
    induction xs with
    | nil => simp [total,cnt]
    | cons i xs ih =>
      rw [total_cons,cnt_cons,List.length_cons,Nat.succ_mul xs.length,Nat.mul_add 1024 (cnt xs P),
        Nat.add_mul (1024*cnt xs P)]
      by_cases yes : P i
      · rw [ite_eq_left yes,Nat.mul_one]
        have le : mass i≤n := by
          unfold mass
          simpa using cnt_le (List.finRange n) (fun j => V≤128*sq (rows y i j))
        omega
      · rw [ite_eq_right yes,Nat.mul_zero,Nat.zero_mul]
        have := cold i yes
        omega
  have a := upper (List.finRange m)
  rw [List.length_finRange] at a
  rw [grouping] at many
  change m*n≤512*total (List.finRange m) mass at many
  change m≤1024*cnt (List.finRange m) P
  apply Nat.le_of_mul_le_mul_right _ hn
  omega

def concentration := 2048
def contrast := 2^40

theorem block_band (y : Point (m*n)) {V : Nat} (pos : 0<V) (hn : 131072≤n)
    (cap : n*V < 2^s) (top : norm y≤1024*(m*n)*V)
    (many : m*n≤512*cnt (List.finRange (m*n)) (fun i => V≤128*sq (y i))) :
    ∃ z : Fin s, Dense concentration (fun i =>
      2^z.val≤norm (rows y i) ∧ norm (rows y i) ≤ contrast*2^z.val) := by
  let T := n*V
  have le : 131072≤T := Nat.le_trans hn (Nat.le_mul_of_pos_right n pos)
  let z := (T/131072).log2
  have lo : 131072*2^z≤T := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0<131072)).mp
      (Nat.log2_self_le (by omega))
  have hi : T<262144*2^z := by
    have h : T/131072 < 2^(z+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at h;omega
  have zs : z<s := Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_lt cap (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (by change 2^z ≤ T;omega))
  let heavy (i : Fin m) := 4194304*T≤norm (rows y i)
  let X := List.finRange m
  have upper : 4096*cnt X heavy ≤ m := by
    have h := markov X heavy (fun i => norm (rows y i)) (B := 4194304*T) (fun _ l => l)
    have eq : total X (fun i => norm (rows y i))=norm y :=
      (split_sum m n (fun i => sq (y i))).symm
    rw [eq] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0<n) pos)
    unfold T at h
    grind only
  let mid (i : Fin m) := 2^z≤norm (rows y i) ∧ norm (rows y i)≤contrast*2^z
  let warm (i : Fin m) := n*V≤131072*norm (rows y i)
  have midOr : cnt X warm≤cnt X mid+cnt X heavy := by
    apply Nat.le_trans _ (cnt_or _ _ _)
    apply cnt_mono
    intro i _ h
    change T≤131072*norm (rows y i) at h
    unfold mid heavy contrast;omega
  have count : m≤1024*cnt X warm := enough_blocks y pos (by omega) many
  refine ⟨⟨z,zs⟩,?_⟩
  change m≤2048*cnt X mid
  omega

def digits (p D x : Nat) : Point D := fun i => (digit p i.val x : Int)

theorem nonzero (hp : 0<p) {x y : Nat} (ne : x<y) (top : y<p^D) :
    0<norm (diff (digits p D x) (digits p D y)) := by
  apply Nat.lt_of_not_ge
  intro z
  have eq (j : Nat) (hj : j<D) : digit p j x=digit p j y := by
    have u := Nat.le_trans (abs_le_norm _ (⟨j,hj⟩ : Fin D)) z
    change ((digit p j x : Int)-digit p j y).natAbs≤0 at u
    omega
  exact Nat.ne_of_lt ne (BlockSelector.extDigits hp D x y (by omega) top eq)

private theorem bounded (hp : 0<p) (x y : Nat) :
    norm (diff (digits p D x) (digits p D y)) ≤ D*p^2 := by
  have h (i : Fin D) :
      sq (diff (digits p D x) (digits p D y) i) ≤ p^2 := by
    have := BlockSelector.digitLt hp i.val x
    have := BlockSelector.digitLt hp i.val y
    unfold sq diff digits
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  simpa only [norm,total_const,List.length_finRange] using total_mono (List.finRange D) h

private theorem dotBound (hp : 0<p) (x : Nat) (v : Fin D → Bool) :
    (dot (digits p D x) v).natAbs≤D*p := by
  suffices ∀ xs : List (Fin D), (zs xs (term (digits p D x) v)).natAbs≤xs.length*p from
    by simpa [dot] using this (List.finRange D)
  intro xs
  induction xs with
  | nil => simp [zs]
  | cons i xs ih =>
    rw [zs_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ ih
    have := BlockSelector.digitLt hp i.val x
    cases h : v i <;> simp [term,digits,h] <;> omega

theorem linear {a b c : Point D} (line : ∀ i, a i+c i=2*b i) (v : Fin D → Bool) :
    dot a v+dot c v=2*dot b v := by
  unfold dot
  rw [← zs_add,← zs_mul]
  apply zs_congr
  intro j _
  have := line j
  cases h : v j <;> simp [term,h] <;> omega

/-- The sign projection and shell palette combined, with explicit integer inputs. -/
theorem h_le {k d u : Nat} (odd : p%2=1) (cap : N≤p^D) (hd : 0<D)
    (hn : 131072≤n) (len : m*n=16384*D) (hk : 0<k) (dim : n≤k^2)
    (scales : n*(D*p^2)<2^s) (pd : 0<d) (size : 4*N≤2^d)
    (room : 2*d≤2^(3*m)) (few : 2*(s*d)≤2^u) :
    Jsp158.h N ≤ Shell.bound p D m n concentration k contrast d s (D*p) u := by
  have hp : 0<p := by omega
  obtain ⟨A,proj⟩ := uniform hd len (D*p^2)
  let V x := rows (project A (digits p D x))
  apply Shell.h_le odd cap V (Nat.pos_of_mul_pos_right (show 0<m*n by omega))
    (by omega) (by unfold concentration;decide) hk dim pd size room few
  · exact fun x _ _ _ => dotBound hp x _
  · intro a t _ _ ok i j
    constructor
    · apply linear (a := digits p D a) (b := digits p D (a+t)) (c := digits p D (a+2*t))
      intro r; have := ok _ r.isLt; unfold digits; omega
    · apply linear (a := digits p D (a+t)) (b := digits p D (a+2*t)) (c := digits p D (a+3*t))
      intro r; have := ok _ r.isLt; unfold digits; omega
  · intro x y lt last
    let v := diff (digits p D x) (digits p D y)
    have pos : 0<norm v := nonzero hp lt (Nat.lt_of_lt_of_le last cap)
    have small : norm v≤D*p^2 := bounded hp x y
    obtain ⟨top,many⟩ := proj v pos small
    obtain ⟨z,bands⟩ := block_band (project A v) pos hn
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small) scales) top many
    have eq (i : Fin m) : dist (V x i) (V y i)=norm (rows (project A v) i) := by
      unfold dist
      apply congrArg
      funext j
      exact (dot_diff _ _ _).symm
    refine ⟨z,?_⟩
    unfold Moderate
    simp only [eq]
    exact bands

#print axioms h_le
end PathWeaverFormal.Spread
