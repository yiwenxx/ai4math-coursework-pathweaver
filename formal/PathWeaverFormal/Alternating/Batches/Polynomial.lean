import PathWeaverFormal.Alternating.RouteMain

/-! A nearly length-preserving map over the integers. Each input column
is read as a polynomial. Distinct columns remain distinct at all but
fewer than r of the evaluation points. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Sift

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

def value (x : Int) : List Int → Int
  | [] => 0
  | a::cs => a + x*value x cs

def divide (y : Int) : List Int → List Int
  | [] => []
  | [_] => []
  | _::b::cs => value y (b::cs)::divide y (b::cs)

theorem quotient_length (y a : Int) (cs : List Int) :
    (divide y (a::cs)).length=cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons b cs ih => simp [divide,ih]

theorem difference (x y a : Int) (cs : List Int) :
    value x (a::cs)-value y (a::cs) = (x-y)*value x (divide y (a::cs)) := by
  induction cs generalizing a with
  | nil => simp [value,divide]
  | cons b cs ih =>
    have e := ih b
    change a+x*value x (b::cs)-(a+y*value y (b::cs)) =
      (x-y)*(value y (b::cs)+x*value x (divide y (b::cs)))
    grind only

theorem restore (y a : Int) (cs : List Int) (v : value y (a::cs)=0)
    (u : ∀ i∈divide y (a::cs), i=0) : ∀ i∈a::cs, i=0 := by
  induction cs generalizing a with
  | nil => simpa [value] using v
  | cons b cs ih =>
    rw [divide] at u
    have z := u _ (List.mem_cons_self ..)
    rw [value,z] at v
    have p := ih b z (fun _ h => u _ (List.mem_cons_of_mem _ h))
    intro i hi
    exact (List.mem_cons.mp hi).elim (fun e => by omega) (p i)

theorem vanishing {roots : List Int} {cs : List Int} (nd : roots.Nodup)
    (enough : cs.length≤roots.length) (zero : ∀ x∈roots, value x cs=0) :
    ∀ a∈cs, a=0 := by
  induction roots generalizing cs with
  | nil =>
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    simp [this]
  | cons y roots ih =>
    cases cs with
    | nil => simp
    | cons a cs =>
      obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
      have z := zero _ (List.mem_cons_self ..)
      apply restore y a cs z
      apply ih rest
      · rw [quotient_length]
        exact Nat.le_of_succ_le_succ enough
      intro x hx
      have p := difference x y a cs
      rw [z,zero x (List.mem_cons_of_mem _ hx),Int.sub_self] at p
      exact (Int.mul_eq_zero.mp p.symm).resolve_left (fun e => out ((show x=y by omega) ▸ hx))

def evalAt (x : Int) (v : Fin r → Int) := value x ((List.finRange r).map v)

theorem eval_bound (x : Int) (v : Fin r → Int) (e : x.natAbs≤m) (small : ∀ i, (v i).natAbs≤B) :
    (evalAt x v).natAbs ≤ (m+1)^r*B := by
  have aux (I : List (Fin r)) : (value x (I.map v)).natAbs≤(m+1)^I.length*B := by
    induction I with
    | nil => simp [value]
    | cons i I ih =>
      rw [List.map_cons,value,List.length_cons,Nat.pow_succ',Nat.mul_assoc,Nat.succ_mul,
        Nat.add_comm]
      apply Nat.le_trans (Int.natAbs_add_le ..)
      apply Nat.add_le_add
      · exact Nat.le_trans (small i) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul e ih
  simpa only [evalAt,List.length_finRange] using aux (List.finRange r)

theorem eval_sub (x : Int) (f g : Fin r → Int) :
    evalAt x (fun i => f i-g i)=evalAt x f-evalAt x g := by
  unfold evalAt
  induction (List.finRange r) with
  | nil => simp [value]
  | cons i I ih =>
    simp only [List.map_cons,value]
    grind only

theorem eval_mid (x : Int) (f g h : Fin r → Int) (line : ∀ i, f i+h i=2*g i) :
    evalAt x f+evalAt x h=2*evalAt x g := by
  unfold evalAt
  induction (List.finRange r) with
  | nil => simp [value]
  | cons i I ih =>
    simp only [List.map_cons,value]
    have := line i
    grind only

theorem eval_equal {A : List (Fin m)} {f g : Fin r → Int} (nd : A.Nodup)
    (size : r≤A.length) (eq : ∀ i∈A, evalAt (i.val:Int) f=evalAt (i.val:Int) g) : f=g := by
  let c := (List.finRange r).map (fun i => f i-g i)
  let I := A.map (fun i => (i.val:Int))
  have ni : I.Nodup := map_nodup nd (fun i _ j _ e => Fin.ext (by omega))
  have z (x) (hx : x∈I) : value x c=0 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    change evalAt _ (fun i => f i-g i)=0
    rw [eval_sub,eq _ hi,Int.sub_self]
  have a : c.length≤I.length := by simpa only [c,I,List.length_map,List.length_finRange] using size
  funext i
  have p := vanishing ni a z _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  omega

def spread (m n r : Nat) (v : Point (n*r)) (i : Fin m) (j : Fin n) : Int :=
  evalAt (i.val:Int) (fun l => v (join j l))

theorem spread_bounded {v : Point (n*r)} (a : Inside B v) (i : Fin m) :
    Inside ((m+1)^r*B) (spread m n r v i) :=
  fun _ => eval_bound _ _ (by simp) (fun _ => a _)

theorem spread_line {a b c z : Point (n*r)} (v : Line a b c z) (i : Fin m) :
    Line (spread m n r a i) (spread m n r b i) (spread m n r c i) (spread m n r z i) :=
  fun j => ⟨eval_mid _ _ _ _ (fun l => (v (join j l)).1),
    eval_mid _ _ _ _ (fun l => (v (join j l)).2)⟩

theorem spread_dense {b c : Point (n*r)} (v : b≠c)
    (room : m+g*r≤g*m) :
    Dense g (fun i => spread m n r b i ≠ spread m n r c i) := by
  let E (i) := spread m n r b i = spread m n r c i
  let A := Sift.pick (List.finRange m) E
  have l : A.length<r := by
    apply Nat.lt_of_not_ge
    intro h
    apply v
    funext u
    obtain ⟨⟨j,l⟩,rfl⟩ := pair_index u
    have q : (fun l => b (join j l))=(fun l => c (join j l)) :=
      eval_equal (Sift.nodup_pick _ (List.nodup_finRange _)) h
        (fun _ hi => congrFun (Sift.picked.mp hi).2 j)
    exact congrFun q l
  unfold Dense
  have a := congrArg (g*·) (cnt_neg (List.finRange m) E)
  rw [List.length_finRange,Nat.mul_add] at a
  have e : cnt (List.finRange m) E<r := l
  have u := Nat.mul_le_mul_left g (Nat.le_of_lt e)
  change m≤g*cnt (List.finRange m) (fun i => ¬E i)
  omega

end
end Batches
end PathWeaverFormal.Alternating
