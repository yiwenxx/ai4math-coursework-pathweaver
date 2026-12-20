import PathWeaverFormal.CompactOrientation
import PathWeaverFormal.UniversalSelector

/-!
For independent sets of size floor(m/4), charge both the maximum
length of a list and the bits needed to name one of the possible lists
on each side. The optimum in this model has order sqrt(m).
-/
namespace PathWeaverFormal.CompactSelector
open Classical Sift FiniteTables UniversalSelector CompactOrientation
variable {m k t L H z : Nat}

abbrev Probe (m L : Nat) := Fin L → Fin m

def Fits (m k : Nat) := ∃ (L : Nat) (xs ys : List (Probe m L)) (F G : Input m → Probe m L),
  L≤k ∧ xs.length<2^k ∧ ys.length<2^k ∧
  (∀ X, count X=m/4 → F X ∈ xs) ∧ (∀ Z, count Z=m/4 → G Z ∈ ys) ∧
  Works (m/4) (m/4) F G

theorem lower (fit : Fits m k) : m<4*k^2 := by
  obtain ⟨L,xs,ys,F,G,l,u,v,a,b,ok⟩ := fit
  have c := labels xs ys F G id id u v (by omega) (by omega) a b ok
  have d := Nat.mul_le_mul_left k l
  rw [Nat.pow_two]
  omega

def avoids (X : Input m) (v : Probe m L) := ∀ i, ¬X (v i)
def inside (X : Input m) (v : Probe m L) := ∀ i, X (v i)

noncomputable def inputs (m : Nat) : List (Input m) :=
  (samples [true,false] m).map (fun f i => f i=true)

theorem input_mem (X : Input m) : X ∈ inputs m := by
  let f := fun i => decide (X i)
  exact List.mem_map.mpr ⟨f,row_mem _,funext (fun i => propext (by simp [f]))⟩

theorem input_size (m : Nat) : (inputs m).length=2^m := by
  rw [inputs,List.length_map,length_samples];rfl

private theorem amount (p : 4≤t) (sm : m≤t^2) :
    2^(2*t)*2^(4*t)*4*(m+1)*(m/4)^(12*t)≤(m-m/4)^(12*t) := by
  have small : m<2^(2*t) := by
    apply Nat.lt_of_le_of_lt sm
    rw [Nat.mul_comm 2 t,Nat.pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  apply Nat.le_trans _ (Nat.pow_le_pow_left (by omega : 2*(m/4)≤m-m/4) (12*t))
  rw [Nat.mul_pow]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.mul_le_mul_left _ small)
  rw [show 4=2^2 by decide,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem price (p : 4≤t) (sm : m≤t^2) (pm : 0<m) :
    2^(4*t)*((m^(12*t)/(m-m/4)^(12*t)+1)*(m+1)) < 2^(19*t) := by
  have ep : 0<(m-m/4)^(12*t) := Nat.pow_pos (by omega)
  have b : m^(12*t)/(m-m/4)^(12*t)≤2^(12*t) := by
    apply (Nat.div_le_iff_le_mul ep).mpr
    have a := Nat.pow_le_pow_left (by omega : m≤2*(m-m/4)) (12*t)
    rw [Nat.mul_pow] at a
    omega
  have u : m+1≤2^(2*t) := by
    apply Nat.lt_of_le_of_lt sm
    rw [Nat.mul_comm 2 t,Nat.pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  have v : m^(12*t)/(m-m/4)^(12*t)+1≤2^(12*t+1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (12*t)
    omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul v u))
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem select (table : Fin H → Fin z → Probe m L)
    (P : Matrix H) (meet : Meets P t) (pH : 0<H) (pz : 0<z)
    (hit : ∀ X, count X=m/4 → ∀ i, ∃ j, avoids X (table i j))
    (rare : ∀ X, count X=m/4 → successes table (fun v => ∃ j, inside X (v j)) < t) :
    ∃ a : Input m → Fin H, ∃ b : Input m → Fin z, ∀ X, count X=m/4 →
      avoids X (table (a X) (b X)) ∧ ∀ i, (∃ j, inside X (table i j)) → P (a X) i=true := by
  have get (X : Input m) : ∃ p : Fin H × Fin z, count X=m/4 →
      avoids X (table p.1 p.2) ∧ ∀ i, (∃ j, inside X (table i j)) → P p.1 i=true := by
    by_cases h : count X=m/4
    · obtain ⟨f,cover⟩ := GridSelection.covered_of_count
        (S:=fun i => ∃ j, inside X (table i j)) pH (Nat.le_of_lt (rare X h))
      obtain ⟨a,good⟩ := meet f
      obtain ⟨b,ok⟩ := hit X h a
      refine ⟨(a,b),fun _ => ⟨ok,?_⟩⟩
      intro i hi
      obtain ⟨j,rfl⟩ := cover i hi
      exact good j
    · exact ⟨(⟨0,pH⟩,⟨0,pz⟩),fun e => False.elim (h e)⟩
  exact ⟨fun X => (choose (get X)).1,fun X => (choose (get X)).2,fun X => choose_spec (get X)⟩

theorem upper (p : 4≤t) (pm : 0<m) (sm : m≤t^2) : Fits m (19*t) := by
  let L := 12*t
  let H := 2^(4*t)
  let vs := samples (List.finRange m) L
  have len : vs.length=m^L := by simp [vs,length_samples]
  have size : 2*(inputs m).length≤2^(m+1) := by simp [input_size,Nat.pow_succ']
  have gap : (inputs m).length < (2^(2*t))^t := by
    rw [input_size,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_two]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨z,pz,ez,T,_,hit,rare⟩ := sizedTables vs (inputs m) inside
    (by rw [len];exact Nat.pow_pos pm) (Nat.pow_pos (by omega : 0<m-m/4))
    (by rw [len];exact Nat.pow_le_pow_left (Nat.sub_le _ _) L)
    (Nat.succ_pos _) size (amount p sm) gap
  have all (X : Input m) : cnt vs (inside X) = (count X)^L := cnt_all _ X L
  have safe (X : Input m) (h : count X=m/4) (i : Fin H) : ∃ j, avoids X (T i j) := by
    have comp : count (fun j => ¬X j) = m-m/4 := by
      have b := cnt_neg (List.finRange m) X
      rw [List.length_finRange] at b
      unfold count at *
      omega
    exact hit _ (input_mem (fun j => ¬X j)) (by rw [all,comp];exact Nat.le_refl _) i
  have few (X : Input m) (h : count X=m/4) :
      successes T (fun v => ∃ j, inside X (v j)) < t :=
    rare X (input_mem X) (by rw [all,h];exact Nat.le_refl _)
  obtain ⟨P,x,y⟩ := exists_matrix (h:=H) p rfl
  obtain ⟨a,b,A⟩ := select T P x (Nat.two_pow_pos _) pz safe few
  obtain ⟨c,d,B⟩ := select T _ y (Nat.two_pow_pos _) pz safe few
  let rows := (grid (List.finRange H) (List.finRange z)).map (fun p => T p.1 p.2)
  have lenRows : rows.length<2^(19*t) := by
    unfold rows
    rw [List.length_map,grid_length,List.length_finRange,
      List.length_finRange,ez,len]
    exact price p sm pm
  have mem (i : Fin H) (j : Fin z) : T i j ∈ rows :=
    List.mem_map.mpr ⟨(i,j),grid_mem.mpr (by simp),rfl⟩
  refine ⟨L,rows,rows,fun X => T (a X) (b X),fun Z => T (c Z) (d Z),
    by unfold L;omega,lenRows,lenRows,fun _ _ => mem _ _,fun _ _ => mem _ _,?_⟩
  intro X Z hX hZ
  obtain ⟨ax,bx⟩ := A X hX
  obtain ⟨az,bz⟩ := B Z hZ
  apply Classical.byContradiction
  intro no
  have u := bx (c Z) ⟨d Z,fun j => Classical.byContradiction
    (fun n => no (Or.inr ⟨j,n,az j⟩))⟩
  have v := bz (a X) ⟨b X,fun i => Classical.byContradiction
    (fun n => no (Or.inl ⟨i,ax i,n⟩))⟩
  simp [opposite,u] at v

#print axioms lower
#print axioms upper
end PathWeaverFormal.CompactSelector
