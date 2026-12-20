import PathWeaverFormal.Alternating.Checks.Drop

/-! Split every old block in half and append a sparse family of integer sums. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches 

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {f : Fin t → Fin J → Fin (m*2)}
    {P : Fin m → Prop} {S : Fin (m*2+t) → Prop}

def halves (X : Cloud m (n*2)) (i : Fin (m*2)) (j : Fin n) :=
  X (unpair i).1 (join j (unpair i).2)

def addRows (X : Cloud (m*2) n) (a : Fin J → Fin (m*2)) (j : Fin n) :=
  ((List.finRange J).map (fun i => X (a i) j)).sum

def expand (f : Fin t → Fin J → Fin (m*2)) (X : Cloud m (n*2)) : Cloud (m*2+t) n :=
  Fin.addCases (motive:=fun _ => Point n) (halves X) (fun i => addRows (halves X) (f i))

theorem get_half (X : Cloud m (n*2)) (i : Fin (m*2)) :
    expand f X (Fin.castAdd t i)=halves X i := Fin.addCases_left i

theorem get_sum (X : Cloud m (n*2)) (i : Fin t) :
    expand f X (Fin.natAdd (m*2) i)=addRows (halves X) (f i) := Fin.addCases_right i

theorem sum_abs (xs : List α) (a : α → Int) (h : ∀ i, (a i).natAbs≤B) :
    (xs.map a).sum.natAbs≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (by have := h i;omega)

theorem sum_line (xs : List α) (a b c : α → Int) (h : ∀ i, a i+c i=2*b i) :
    (xs.map a).sum+(xs.map c).sum=2*(xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons];have := h i;omega

theorem expand_bounded {X : Cloud m (n*2)} (pj : 0<J)
    (h : ∀ i, Inside B (X i)) (i) : Inside (J*B) (expand f X i) := by
  cases i using Fin.addCases with
  | left i =>
    rw [get_half]
    exact fun j => Nat.le_trans (h _ _) (Nat.le_mul_of_pos_left _ pj)
  | right i =>
    rw [get_sum]
    intro j
    exact Nat.le_trans (sum_abs _ _ (fun _ => h _ _))
      (Nat.le_of_eq (by rw [List.length_finRange]))

theorem expand_line {A X Y Z : Cloud m (n*2)} (h : ∀ i, Line (A i) (X i) (Y i) (Z i))
    (i) : Line (expand f A i) (expand f X i) (expand f Y i) (expand f Z i) := by
  cases i using Fin.addCases with
  | left i =>
    simp only [get_half]
    exact fun j => h _ _
  | right i =>
    simp only [get_sum]
    exact fun j => ⟨sum_line _ _ _ _ (fun _ => (h _ _).1),sum_line _ _ _ _ (fun _ => (h _ _).2)⟩

theorem one_value {a b : Fin J → Int} {i : Fin J}
    (eq : ((List.finRange J).map a).sum=((List.finRange J).map b).sum)
    (same : ∀ j, i≠j → a j=b j) : a i=b i := by
  obtain ⟨u,v,h⟩ := List.append_of_mem (List.mem_finRange i)
  have nd := List.nodup_finRange J
  rw [h,List.nodup_append] at nd
  have left : u.map a=u.map b := List.map_congr_left (fun j hj =>
    same j (fun e => nd.2.2 j hj i (List.mem_cons_self ..) e.symm))
  have right : v.map a=v.map b := List.map_congr_left
    (fun j hj => same j (fun e => (List.nodup_cons.mp nd.2.1).1 (e ▸ hj)))
  rw [h,List.map_append,List.map_append,left,List.map_cons,List.map_cons,right,
      List.sum_append,List.sum_append,List.sum_cons,List.sum_cons] at eq
  omega

theorem halves_equal {X Y : Cloud m (n*2)} {i : Fin m}
    (h : ∀ j : Fin 2, halves X (join i j)=halves Y (join i j)) : X i=Y i := by
  funext k
  obtain ⟨⟨a,b⟩,e⟩ := pair_index k
  subst k
  simpa only [halves,unpair_join] using congrFun (h b) a

theorem sum_equal {X Y : Cloud (m*2) n} {a : Fin J → Fin (m*2)} {i : Fin J}
    (h : addRows X a=addRows Y a) (same : ∀ j, i≠j → X (a j)=Y (a j)) :
    X (a i)=Y (a i) :=
  funext (fun k => one_value (a:=fun j => X (a j) k) (b:=fun j => Y (a j) k)
    (congrFun h k) (fun j ne => congrFun (same j ne) k))

def reply (V W J : Nat) := V*(W^2*(W*W^J))

def ask (f : Fin t → Fin J → Fin (m*2)) (a : Fin m → Fin V)
    (b : Fin (m*2+t) → Fin w) (p : Fin (m*t)) : Fin (reply V w J) :=
  let i := (unpair p).1
  let j := (unpair p).2
  join (a i) (join (word 2 (fun l => b (Fin.castAdd t (join i l))))
    (join (b (Fin.natAdd (m*2) j)) (word J (fun k => b (Fin.castAdd t (f j k))))))

theorem check {X Y : Cloud m (n*2)} {a a' : Fin m → Fin V} {b b' : Fin (m*2+t) → Fin w}
    {p : Fin (m*t)}
    (before : ∀ i, a i=a' i → (P i ↔ X i≠Y i))
    (next : ∀ i, b i=b' i → (S i ↔ expand f X i≠expand f Y i))
    (problem : lost P S (unpair p).1 ∨ missing S f (unpair p).2)
    (eq : ask f a b p=ask f a' b' p) : False := by
  obtain ⟨u,v⟩ := join_inj eq
  obtain ⟨l,r⟩ := join_inj v
  obtain ⟨o,s⟩ := join_inj r
  rcases problem with ⟨pos,no⟩|⟨⟨i,pos,only⟩,no⟩
  · apply (before _ u).mp pos
    apply halves_equal
    intro j
    have z := next _ (congrFun (word_inj 2 l) j)
    rw [get_half,get_half] at z
    exact Classical.byContradiction fun ne => no ⟨j,z.mpr ne⟩
  · have h := next _ o
    rw [get_sum,get_sum] at h
    have z (j) := next _ (congrFun (word_inj J s) j)
    simp only [get_half] at z
    apply (z i).mp pos
    apply sum_equal (Classical.byContradiction fun ne => no (h.mpr ne))
    exact fun j ne => Classical.byContradiction fun g => ne (only j ((z j).mpr g))

end
end Checks
end PathWeaverFormal.Alternating
