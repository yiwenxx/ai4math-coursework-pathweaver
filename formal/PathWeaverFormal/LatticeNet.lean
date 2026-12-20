import PathWeaverFormal.LatticeBalls

/-!
Packing in the integer lattice. Counting translates of a small ball
avoids a coordinatewise mesh with an extra dimension-dependent factor.
-/
namespace PathWeaverFormal.LatticeNet
open Classical FiniteTables Shell
variable {D w R : Nat}

def ball (D a : Nat) :=
  (box D a).filter (fun x => decide (norm x≤a))

theorem mem_ball {x : Point D} : x ∈ ball D R ↔ norm x ≤ R := by
  simp only [ball,List.mem_filter,decide_eq_true_eq,mem_box]
  exact ⟨And.right,fun h => ⟨fun i => Nat.le_trans (abs_le_norm x i) h,h⟩⟩

theorem ball_len (D a : Nat) : (ball D a).length=volume D a := by
  unfold volume cnt ball
  congr 2
  funext x
  by_cases h : norm x≤a <;> simp [h]

theorem ball_nd (D a : Nat) : (ball D a).Nodup := (box_nd _ _).filter _

theorem sqadd (x y : Int) : sq (x+y) ≤ 2*sq x+2*sq y := by
  have := Int.sq_nonneg (x-y)
  apply Int.ofNat_le.mp
  simp only [sq_cast,Int.natCast_mul,Int.natCast_add];grind only

theorem sqsub (x y : Int) : sq (x-y) ≤ 2*sq x+2*sq y := by
  simpa [Int.sub_eq_add_neg,sq] using sqadd x (-y)

theorem plus (x y : Point D) :
    norm (fun i => x i+y i) ≤ 2*norm x+2*norm y := by
  unfold norm
  rw [← total_mul,← total_mul,← total_add]
  exact total_mono _ (fun i => sqadd _ _)

theorem dist_same (x : Point D) : dist x x=0 := by
  simp [dist,norm,sq,total_const]

theorem dist_comm (x y : Point D) : dist x y=dist y x := by
  unfold dist norm
  apply congrArg
  funext i
  simp only [sq,← Int.natAbs_neg (x i-y i),Int.neg_sub]

theorem via (x y z : Point D) : dist x z≤2*dist x y+2*dist y z := by
  have h := plus (fun i => x i-y i) (fun i => y i-z i)
  simpa only [dist,show ∀ a b c : Int, a-b+(b-c)=a-c by intros; omega] using h

theorem norm_le (x y : Point D) : norm x≤2*dist x y+2*norm y := by
  simpa [dist] using plus (fun i => x i-y i) y

private def neighbourhood (x : Point D) (w : Nat) :=
  (ball D w).map (fun y i => x i+y i)
private def union (xs : List (Point D)) (w : Nat) := xs.flatMap (fun x => neighbourhood x w)

private theorem close {x y : Point D} (h : y ∈ neighbourhood x w) : dist x y≤w := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have eq : dist x (fun i => x i+z i) = norm z := by
    unfold dist norm
    apply congrArg
    funext j
    change sq (x j-(x j+z j))=sq (z j)
    rw [show x j-(x j+z j) = -z j by omega]
    simp [sq]
  rw [eq]; exact mem_ball.mp hz

private theorem packing (xs : List (Point D)) (w : Nat) :
    ∃ net : List (Point D), net ⊆ xs ∧ (union net w).Nodup ∧
      ∀ x ∈ xs, ∃ y ∈ net, dist x y≤4*w := by
  induction xs with
  | nil => exact ⟨[],by simp [union]⟩
  | cons x xs ih =>
    obtain ⟨net,sub,nd,cov⟩ := ih
    by_cases already : ∃ y ∈ net, dist x y≤4*w
    · refine ⟨net,fun _ h => List.mem_cons_of_mem _ (sub h),nd,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact already
      · exact cov z h
    refine ⟨x::net,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · simp
      · exact List.mem_cons_of_mem _ (sub h)
    · unfold union
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨map_nodup (ball_nd _ _) ?_,nd,?_⟩
      · intro a _ b _ e
        funext i
        have h : x i+a i=x i+b i := congrFun e i
        omega
      · intro a ha b hb eq
        subst b
        obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hb
        have h := close mem
        have := close ha
        have := via x a y
        rw [dist_comm y a] at h
        exact already ⟨y,hy,by omega⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact ⟨z,by simp,by rw [dist_same];omega⟩
      · obtain ⟨y,hy,l⟩ := cov z h
        exact ⟨y,List.mem_cons_of_mem _ hy,l⟩

private theorem shrink_many (D w j : Nat) :
    volume D (2^j*w) ≤ volume D w*(3^D)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := volume_half D (2^(j+1)) w
      (by rw [Nat.pow_succ];have := Nat.pow_pos (by decide : 0<2) (n := j);omega)
    have div : 2^(j+1)/2=2^j := by rw [Nat.pow_succ]; omega
    rw [div] at h
    apply Nat.le_trans h
    rw [Nat.pow_succ (3^D),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

def radius (w : Nat) := 2^28*w

theorem net (D w : Nat) :
    ∃ ys : List (Point D), ys.length≤2^(60*D) ∧ (∀ y ∈ ys, norm y≤radius w) ∧
      ∀ x : Point D, norm x≤radius w → ∃ y ∈ ys, dist x y≤4*w := by
  obtain ⟨ys,sub,distinct,covers⟩ := packing (ball D (radius w)) w
  refine ⟨ys,?_,fun _ h => mem_ball.mp (sub h),fun x hx => covers x (mem_ball.mpr hx)⟩
  have contained : union ys w ⊆ ball D (2^30*w) := by
    intro z hz
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hz
    have a := mem_ball.mp (sub hx)
    have c := close h
    have f := norm_le z x
    rw [dist_comm z x] at f
    unfold radius at a
    exact mem_ball.mpr (by omega)
  have len (xs : List (Point D)) : (union xs w).length=xs.length*volume D w := by
    induction xs with
    | nil => simp [union]
    | cons a xs ih =>
      unfold union at *
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [neighbourhood,ball_len]
  have bound := List.Nodup.length_le_of_subset distinct contained
  rw [len,ball_len] at bound
  apply Nat.le_of_mul_le_mul_left _ (volume_pos D w)
  rw [Nat.mul_comm (volume D w)]
  apply Nat.le_trans (Nat.le_trans bound (shrink_many D w 30))
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide : 3≤2^2) D) 30)
  rw [← Nat.pow_mul,← Nat.pow_mul,show 2*(D*30)=60*D by omega]
  exact Nat.le_refl _

#print axioms net
end PathWeaverFormal.LatticeNet
