import PathWeaverFormal.FiniteTables

/-!
A short description for the two lists. A random bipartite orientation
with 2^(4t) vertices on either side realizes all demands of length t.
-/
namespace PathWeaverFormal.CompactOrientation
open Classical FiniteTables
variable {t h : Nat}

abbrev Row (h : Nat) := Fin h → Bool
abbrev Matrix (h : Nat) := Fin h → Row h
def rows (h : Nat) := samples [true,false] h
def matrices (h : Nat) := samples (rows h) h
def demands (h t : Nat) := samples (List.finRange h) t

theorem row_mem (x : Row h) : x ∈ rows h :=
  mem_samples.mpr (fun i => by cases e : x i <;> simp)
theorem full (P : Matrix h) : P ∈ matrices h :=
  mem_samples.mpr (fun _ => row_mem _)

def hit (is : List (Fin h)) (x : Row h) := ∀ i ∈ is, x i=true

private def flip (i : Fin h) (x : Row h) (j : Fin h) := if j=i then !x j else x j

private theorem inject (i : Fin h) : Function.Injective (flip i) := by
  have eq (x : Row h) : flip i (flip i x)=x := by
    funext j
    by_cases h : j=i <;> simp [flip,h]
  intro x y e
  exact (eq x).symm.trans ((congrArg (flip i) e).trans (eq y))

theorem hit_count (is : List (Fin h)) :
    (rows h).length≤2^is.length*cnt (rows h) (hit is) := by
  induction is with
  | nil =>
    rw [cnt_congr _ (Q:=fun _ => True) (fun _ _ => by simp [hit]),cnt_const]
    simp
  | cons i is ih =>
    let bad := fun x : Row h => hit is x ∧ x i=false
    have e : cnt (rows h) (hit is)=cnt (rows h) bad+cnt (rows h) (hit (i::is)) := by
      apply cnt_pieces
      · intro x
        simp only [bad,hit,List.mem_cons]
        cases a : x i <;> grind
      · intro x b g
        have := g i (List.mem_cons_self ..)
        exact Bool.false_ne_true (b.2.symm.trans this)
    have l : cnt (rows h) bad≤cnt (rows h) (hit (i::is)) := by
      apply cnt_inject (samples_nodup (by decide : [true,false].Nodup) _) _ (inject i)
      intro x _ hx
      refine ⟨row_mem _,?_⟩
      intro j hj
      by_cases p : j=i
      · simp [flip,p,hx.2]
      · exact (ite_eq_right p).trans (hx.1 j ((List.mem_cons.mp hj).resolve_left p))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ (by omega))

def needs (f : Fin t → Fin h) (x : Row h) := ∀ i, x (f i)=true

theorem needs_count (f : Fin t → Fin h) :
    (rows h).length≤2^t*cnt (rows h) (needs f) := by
  have e := hit_count ((List.finRange t).map f)
  rw [List.length_map,List.length_finRange] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (cnt_mono
    (fun x _ hx i => hx _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))))

def miss (f : Fin t → Fin h) (P : Matrix h) := ∀ i, ¬needs f (P i)

theorem miss_count (f : Fin t → Fin h) (size : h=2^(4*t)) :
    2^(2^(3*t))*cnt (matrices h) (miss f) ≤ (matrices h).length := by
  have u := half (x:=cnt (rows h) (fun x => ¬needs f x))
    (y:=cnt (rows h) (needs f)) (Nat.two_pow_pos t) (by rw [cnt_neg];exact needs_count _)
  rw [cnt_neg] at u
  have l := Nat.pow_le_pow_left u (2^(3*t))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,
    show t+3*t=4*t by omega,← size] at l
  unfold matrices miss
  rw [cnt_all _ (fun x => ¬needs f x),length_samples]
  exact l

def opposite (P : Matrix h) (y x : Fin h) := !P x y

private theorem inj : Function.Injective (opposite (h:=h)) := by
  intro x y e
  have f (a : Matrix h) : opposite (opposite a)=a := by
    funext i j; simp [opposite]
  exact (f x).symm.trans ((congrArg opposite e).trans (f y))

def fails (t : Nat) (P : Matrix h) := ∃ f ∈ demands h t, miss f P

def Meets (P : Matrix h) (t : Nat) := ∀ f : Fin t → Fin h, ∃ i, needs f (P i)

private theorem meets (P : Matrix h) (a : ¬fails t P) : Meets P t := by
  intro f
  apply Classical.byContradiction
  intro no
  exact a ⟨f,mem_samples.mpr (fun _ => List.mem_finRange _),fun i w => no ⟨i,w⟩⟩

private theorem enough (p : 4≤t) (size : h=2^(4*t)) :
    2*(demands h t).length < 2^(2^(3*t)) := by
  rw [demands,length_samples,List.length_finRange,size,← Nat.pow_mul,← Nat.pow_succ']
  apply Nat.pow_lt_pow_right (by decide)
  have b : t*t≤2^(t+t) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self)
  have l : 8*2^(t+t)≤2^(3*t) := by
    rw [show 8=2^3 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_assoc]
  have := Nat.two_pow_pos (t+t)
  omega

theorem exists_matrix (p : 4≤t) (size : h=2^(4*t)) :
    ∃ P : Matrix h, Meets P t ∧ Meets (opposite P) t := by
  let Q := fun P : Matrix h => fails t (opposite P)
  have l : cnt (matrices h) Q ≤ cnt (matrices h) (fails t) :=
    cnt_inject (samples_nodup (samples_nodup (by decide : [true,false].Nodup) h) h)
      _ inj (fun _ _ w => ⟨full _,w⟩)
  have v : 2^(2^(3*t))*cnt (matrices h) (fails t) ≤
      (demands h t).length*(matrices h).length :=
    cnt_union _ _ miss (fun f _ => miss_count f size)
  apply Classical.byContradiction
  intro no
  have c (P : Matrix h) : fails t P ∨ Q P := by
    by_cases b : fails t P
    · exact Or.inl b
    · exact Or.inr (Classical.byContradiction (fun z => no ⟨P,meets P b,meets _ z⟩))
  have a := cnt_or (matrices h) (fails t) Q
  rw [cnt_congr _ (Q:=fun _ => True) (fun i _ => ⟨fun _ => trivial,fun _ => c i⟩),
    cnt_const,ite_true] at a
  have pos : 0<(matrices h).length := List.length_pos_of_mem (full (fun _ _ => true))
  have u := Nat.mul_lt_mul_of_pos_right (enough p size) pos
  apply Nat.not_le_of_lt u
  apply Nat.le_trans (Nat.mul_le_mul_left _ (by omega :
    (matrices h).length≤2*cnt (matrices h) (fails t)))
  rw [Nat.mul_left_comm,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ v

#print axioms exists_matrix
end PathWeaverFormal.CompactOrientation
