import PathWeaverFormal.Spread
import PathWeaverFormal.GridSelection

/-! Quantizing distances to both faces of an integer interval. A short list includes every place where a small displacement can change the label. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette

variable {a e s : Nat} {x y : Int}

def side (e : Nat) := 2^e
def width (a e : Nat) := 2^(e-a)
def weight (e : Nat) := side e*side e

theorem side_pos (e : Nat) : 0<side e := Nat.two_pow_pos _
theorem width_pos (a e : Nat) : 0<width a e := Nat.two_pow_pos _
theorem weight_pos (e : Nat) : 0<weight e := Nat.mul_pos (side_pos _) (side_pos _)
theorem width_mul (h : a≤e) : width a e * 2^a=side e := by
  rw [width,side,← Nat.pow_add,Nat.sub_add_cancel h]

def left (e : Nat) (x : Int) := (side e+1:Int)+x
def eqTag (e : Nat) (x y : Int) :=
  (left e x).toNat.log2=(left e y).toNat.log2 ∧
  (left e (-x)).toNat.log2=(left e (-y)).toNat.log2

private theorem stable_left (xb : x.natAbs≤side e) (_yb : y.natAbs≤side e)
    (h : (left e x).toNat.log2=(left e y).toNat.log2) :
    -(side e:Int)≤2*x-y := by
  have l := Nat.log2_self_le (show (left e x).toNat≠0 by unfold left;omega)
  have u := Nat.lt_log2_self (n:=(left e y).toNat)
  rw [← h,Nat.pow_succ] at u
  unfold left at *
  omega

theorem stay (xb : x.natAbs≤side e) (yb : y.natAbs≤side e) (h : eqTag e x y) :
    (2*x-y).natAbs≤side e := by
  have := stable_left xb yb h.1
  have := stable_left (x:=-x) (y:=-y) (by omega) (by omega) h.2
  omega

def edge (a e : Nat) : List Int :=
  (List.range (a+3)).flatMap (fun j =>
    (interval (width a e)).map (fun i => (2^(e-a+j):Nat) + i - (side e+1:Int)))

def marks (a e : Nat) : List Int :=
  if a≤e then edge a e ++ (edge a e).map Int.neg else []

private theorem edge_len (a e : Nat) :
    (edge a e).length=(a+3)*(2*width a e+1) := by
  unfold edge
  generalize w : a+3=t
  have b (xs : List Nat) : (xs.flatMap (fun j =>
      (interval (width a e)).map (fun i => (2^(e-a+j):Nat) + i - (side e+1:Int)))).length=
      xs.length*(2*width a e+1) := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul xs.length]
      simp [interval];omega
  rw [b,List.length_range]

theorem marks_len (a e : Nat) : (marks a e).length*2^a≤
    (2*side e+1)*(4*(a+3)) := by
  unfold marks
  split
  · rename_i h
    rw [List.length_append,List.length_map,edge_len]
    have l : 2*width a e+1≤3*width a e := by have := width_pos a e;omega
    have z := Nat.mul_le_mul_right (2^a) (Nat.mul_le_mul_left (a+3) l)
    have k := width_mul h
    have r : (a+3)*(3*width a e)*2^a=(a+3)*(3*side e) := by
      rw [← k];ac_rfl
    rw [r] at z
    rw [Nat.add_mul]
    grind only
  · simp

private theorem mem_interval (t : Nat) (i : Int) (le : i.natAbs≤t) : i∈interval t := by
  exact List.mem_map.mpr ⟨(i+t).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem edge_mem {j : Nat} (lo : e-a≤j) (hi : j≤e+2)
    (h : (left e x-(2^j:Nat)).natAbs≤width a e) : x ∈ edge a e := by
  apply List.mem_flatMap.mpr
  let l := j-(e-a)
  have eq : e-a+l=j := by unfold l;omega
  refine ⟨l,List.mem_range.mpr (by unfold l;omega),List.mem_map.mpr
    ⟨_,mem_interval _ _ h,?_⟩⟩
  rw [eq];unfold left;omega

private theorem face (hb : x.natAbs≤side e) (hd : (x-y).natAbs<width a e)
    (m : x ∉ edge a e) :
    y≥-(side e:Int) ∧ (left e x).toNat.log2=(left e y).toNat.log2 := by
  have g : (width a e:Int)<left e x := by
    apply Int.lt_of_not_ge
    intro no
    exact m (edge_mem (j:=e-a) (by omega) (by omega) (by unfold left width at *;omega))
  have p : 0<left e y := by unfold left at *;omega
  refine ⟨by unfold left at p;omega,?_⟩
  have steps (j) (le : j≤e+2) :
      (2^j≤(left e x).toNat ↔ 2^j≤(left e y).toNat) := by
    by_cases lo : e-a≤j
    · apply Classical.byContradiction
      intro no
      exact m (edge_mem lo le (by unfold left at *;omega))
    · have h : 2^j≤width a e := Nat.pow_le_pow_right (by decide) (by omega)
      have close : (left e x - left e y).natAbs<width a e := by
        rw [show left e x-left e y=x-y by unfold left;omega];exact hd
      by_cases hy : 2^j≤(left e y).toNat
      · omega
      · exact False.elim (m (edge_mem (j:=e-a) (by omega) (by omega)
          (by unfold width at *;omega)))
  have cap (v : Int) (b : v≤(side e:Int)+width a e) : (left e v).toNat.log2≤e+2 := by
    have le := Nat.log2_self_le (n:=(left e v).toNat)
    by_cases u : (left e v).toNat=0
    · rw [u];simp
    have k := le u
    have := Nat.pow_le_pow_right (by decide : 0<2) (show e-a≤e by omega)
    have top : (left e v).toNat<2^(e+3) := by
      rw [Nat.pow_add]
      unfold left side width at *
      have := Nat.two_pow_pos e
      omega
    exact Nat.le_of_not_gt fun t => Nat.not_le_of_lt top
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) t) k)
  have one := (steps _ (cap x (by omega))).mp (Nat.log2_self_le (by omega))
  have two := (steps _ (cap y (by omega))).mpr (Nat.log2_self_le (by omega))
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun t => Nat.not_le_of_lt (Nat.lt_log2_self (n:=(left e y).toNat))
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) t) one)
  · exact Nat.le_of_not_gt fun t => Nat.not_le_of_lt (Nat.lt_log2_self (n:=(left e x).toNat))
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) t) two)

theorem stable (hb : x.natAbs≤side e) (m : x ∉ marks a e)
    (hd : (x-y).natAbs<width a e) : y.natAbs≤side e ∧ eqTag e x y := by
  by_cases le : a≤e
  · rw [marks,ite_eq_left le] at m
    have h := face hb hd (fun t => m (List.mem_append_left _ t))
    have k := face (a:=a) (e:=e) (x:=-x) (y:=-y) (by omega) (by omega)
      (fun t => m (List.mem_append_right _ (List.mem_map.mpr ⟨_,t,by change - -x=x;omega⟩)))
    exact ⟨by omega,h.2,k.2⟩
  · rw [width,show e-a=0 by omega,Nat.pow_zero] at hd
    rw [show y=x by omega]
    exact ⟨hb,rfl,rfl⟩

end PathWeaverFormal.Alternating
