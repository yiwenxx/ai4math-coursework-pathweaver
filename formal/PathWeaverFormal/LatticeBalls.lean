import PathWeaverFormal.ShellGeometry

/-!
Discrete balls with small inner volume and controlled outer volume.
Maximize V(t) / Q^t. Halving each coordinate bounds the maximizing
t by the dimension, independently of the squared step scale.
-/
namespace PathWeaverFormal.Shell
open Classical FiniteTables
variable {n m B w q j r T : Nat}

def interval (B : Nat) : List Int :=
  (List.range (2*B+1)).map (fun x : Nat => (x : Int)-B)
def box (n B : Nat) := samples (interval B) n
def Inside (B : Nat) (x : Point n) := ∀ i, (x i).natAbs ≤ B

theorem mem_box {x : Point n} : x ∈ box n B ↔ Inside B x := by
  rw [box,mem_samples]
  constructor
  · intro h i
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (h i)
    have := List.mem_range.mp ha
    omega
  · intro h i
    have := h i
    exact List.mem_map.mpr ⟨(x i+B).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem box_len (n B : Nat) : (box n B).length=(2*B+1)^n := by
  simp [box,length_samples,interval]

theorem box_nd (n B : Nat) : (box n B).Nodup :=
  samples_nodup (map_nodup List.nodup_range (by intros;omega)) _

noncomputable def volume (n a : Nat) := cnt (box n a) (fun x => norm x≤a)

theorem volume_pos (n a : Nat) : 0<volume n a := by
  let z : Point n := fun _ => 0
  have e : norm z=0 := by simp [norm,z,sq,total_const]
  exact cnt_nonzero (x := z) (mem_box.mpr (fun _ => Nat.zero_le _)) (by omega)

theorem volume_at {x : Point n} {a : Nat} (inside : Inside B x) (room : a+B≤T) :
    cnt (box n T) (fun y => dist x y≤a)=volume n a := by
  let f (y : Point n) (i : Fin n) := x i-y i
  have inj : Function.Injective f := by
    intro y z e
    funext i
    have h := congrFun e i
    unfold f at h
    omega
  apply Nat.le_antisymm
  · apply cnt_inject (box_nd _ _) f inj
    intro y _ h
    exact ⟨mem_box.mpr (fun i => Nat.le_trans (abs_le_norm (f y) i) h),h⟩
  · apply cnt_inject (box_nd _ _) f inj
    intro y _ h
    have e : dist x (f y)=norm y := by
      unfold dist; apply congrArg; funext i; unfold f; omega
    refine ⟨mem_box.mpr ?_,e ▸ h⟩
    intro i
    have := inside i
    have := Nat.le_trans (abs_le_norm y i) h
    unfold f; omega

private def shrink (x : Int) : Int := if x<0 then -((-x)/2) else x/2

private theorem shrink_sq (x : Int) : 4*sq (shrink x) ≤ sq x := by
  have h : 2*(shrink x).natAbs ≤ x.natAbs := by unfold shrink; split <;> omega
  have u := Nat.mul_le_mul h h
  unfold sq
  apply Nat.le_trans _ u
  exact Nat.le_of_eq (by rw [show 4=2*2 by decide]; ac_rfl)

private def shrinkVec (x : Point n) (i : Fin n) := shrink (x i)

theorem volume_half (n t w : Nat) (ht : 2≤t) :
    volume n (t*w) ≤ volume n (t/2*w)*3^n := by
  let small := (box n (t/2*w)).filter (fun x => @decide (norm x≤t/2*w) (propDecidable _))
  let restore (x y : Point n) (i : Fin n) := 2*x i+y i
  let expand (xs : List (Point n)) := xs.flatMap (fun x => (box n 1).map (restore x))
  have size (xs : List (Point n)) : (expand xs).length = xs.length*3^n := by
    induction xs with
    | nil => simp [expand]
    | cons x xs ih =>
      unfold expand at *
      simp only [List.flatMap_cons,List.length_append,List.length_map,box_len,ih,List.length_cons]
      rw [Nat.succ_mul xs.length,Nat.add_comm]
  change _ ≤ small.length*3^n
  rw [← size]
  unfold volume cnt
  apply List.Nodup.length_le_of_subset ((box_nd _ _).filter _)
  intro x hx
  have h : norm x≤t*w := @of_decide_eq_true _ (propDecidable _) (List.mem_filter.mp hx).2
  have shr : 4*norm (shrinkVec x)≤norm x := by
    unfold norm
    rw [← total_mul]
    exact total_mono _ (fun i => shrink_sq (x i))
  have mid : norm (shrinkVec x)≤t/2*w := by
    have l := Nat.mul_le_mul_right w (show t≤4*(t/2) by omega)
    rw [Nat.mul_assoc] at l
    omega
  have sm : shrinkVec x ∈ small := List.mem_filter.mpr ⟨mem_box.mpr
    (fun i => Nat.le_trans (abs_le_norm _ i) mid),@decide_eq_true _ (propDecidable _) mid⟩
  let rem (i : Fin n) := x i-2*shrink (x i)
  refine List.mem_flatMap.mpr ⟨_,sm,List.mem_map.mpr ⟨rem,mem_box.mpr ?_,?_⟩⟩
  · intro i
    unfold rem shrink; split <;> omega
  · funext i
    unfold restore rem shrinkVec; omega

theorem maximum (F : Nat → Nat) (hq : 0<q) (s : Nat) :
    ∃ t, t≤s ∧ ∀ i, i≤s → F i*q^t ≤ F t*q^i := by
  induction s with
  | zero => exact ⟨0,by omega,fun i hi => by rw [show i=0 by omega];exact Nat.le_refl _⟩
  | succ s ih =>
    obtain ⟨t,ht,h⟩ := ih
    by_cases le : F (s+1)*q^t ≤ F t*q^(s+1)
    · refine ⟨t,by omega,?_⟩
      intro i hi
      by_cases eq : i=s+1
      · rwa [eq]
      · exact h i (by omega)
    · refine ⟨s+1,Nat.le_refl _,?_⟩
      intro i hi
      by_cases eq : i=s+1
      · rw [eq];exact Nat.le_refl _
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hq (n := t))
      calc
        _ = F i*q^t*q^(s+1) := by ac_rfl
        _ ≤ F t*q^i*q^(s+1) := Nat.mul_le_mul_right _ (h i (by omega))
        _ = F t*q^(s+1)*q^i := by ac_rfl
        _ ≤ F (s+1)*q^t*q^i := Nat.mul_le_mul_right _ (Nat.le_of_not_ge le)
        _ = _ := by ac_rfl


/-- A single radius works at every point of a common padded box. -/
theorem good_radius (hn : 0<n) (hw : 0<w) (hq : 16≤q) (j B : Nat) :
    ∃ r X Y, r≤n ∧ 0<Y ∧ ∀ x : Point n, Inside B x →
      cnt (box n X) (fun y => dist x y≤r*w)=Y ∧
      q * cnt (box n X) (fun y => dist x y+w≤r*w) ≤ Y ∧
      cnt (box n X) (fun y => dist x y≤(r+j)*w) ≤ Y*q^j := by
  have pos : 0<q := by omega
  obtain ⟨r,_,opt⟩ := maximum (fun t => volume n (t*w)) pos (n+j)
  have top : r≤n := by
    apply Nat.le_of_not_gt
    intro lt
    have opt' := opt (r/2) (by omega)
    have shrinkBound := volume_half n r w (by omega)
    have h := Nat.le_trans opt' (Nat.mul_le_mul_right _ shrinkBound)
    rw [Nat.mul_assoc] at h
    have le := Nat.le_of_mul_le_mul_left h (volume_pos n (r/2*w))
    have big : 3^n<q^(r-r/2) := by
      have base := Nat.pow_lt_pow_left (by decide : 3<4) (Nat.ne_of_gt hn)
      have b : 4^2≤q := by omega
      apply Nat.lt_of_lt_of_le base
      apply Nat.le_trans _ (Nat.pow_le_pow_left b _)
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have higher := Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos pos (n := r/2))
    rw [← Nat.pow_add,Nat.sub_add_cancel (show r/2≤r by omega)] at higher
    exact Nat.not_le_of_lt higher le
  refine ⟨r,(r+j)*w+B,volume n (r*w),top,volume_pos _ _,?_⟩
  intro x hx
  have room := Nat.mul_le_mul_right w (show r≤r+j by omega)
  rw [volume_at hx (a := r*w) (by omega),volume_at hx (a := (r+j)*w) (by omega)]
  refine ⟨rfl,?_,?_⟩
  · cases r with
    | zero =>
      rw [cnt_congr _ (Q := fun _ => False) (by intro y _; simp; omega),cnt_const]
      simp
    | succ r =>
      have eq : (fun y => dist x y+w≤(r+1)*w) = (fun y => dist x y≤r*w) := by
        funext y; rw [Nat.succ_mul];exact propext (by omega)
      have r' := Nat.mul_le_mul_right w (show r≤(r+1)+j by omega)
      rw [eq,volume_at hx (by omega)]
      have h := opt r (by omega)
      rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_comm (volume n (r*w)) q] at h
      exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos pos)
  · have h := opt (r+j) (by omega)
    rw [Nat.add_comm r j, Nat.pow_add,← Nat.mul_assoc,Nat.add_comm j r] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos pos)

#print axioms good_radius
end PathWeaverFormal.Shell
