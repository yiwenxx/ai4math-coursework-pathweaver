import PathWeaverFormal.ParityFiber.Pivots

/-!
Monomials and the Boolean interval formula for a point mass.
We use the two possible first bits to invert the subset sum.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

theorem all_rows (x : Row n) : x∈signs n :=
  mem_samples.mpr (by intro i;cases x i <;> simp)

theorem distinct (n : Nat) : (signs n).Nodup :=
  samples_nodup (by decide : [false,true].Nodup) n

def push (a : Bool) (x : Row n) : Row (n+1) := Fin.cases a x
def rest (x : Row (n+1)) : Row n := fun i => x i.succ

@[simp] theorem head_push (a : Bool) (x : Row n) : push a x 0=a := Fin.cases_zero
@[simp] theorem rest_push (a : Bool) (x : Row n) : rest (push a x)=x :=
  by funext i;simp [push,rest]

theorem head_rest (x : Row (n+1)) : push (x 0) (rest x)=x := by
  funext i;cases i using Fin.cases <;> simp [push,rest]

theorem push_weight (a : Bool) (x : Row n) :
    weight (push a x)=weight x + if a then 1 else 0 := weight_cons a x

theorem weight_head (x : Row (n+1)) :
    weight x=weight (rest x) + if x 0 then 1 else 0 :=
  (congrArg weight (head_rest x).symm).trans (push_weight _ _)

theorem rows (n : Nat) :
    signs (n+1)=(signs n).map (push false) ++ (signs n).map (push true) := by
  unfold signs push
  rw [samples,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]

def mask (a x : Row n) := decide (∀ i, a i=true → x i=true)

theorem mask_head (a x : Row (n+1)) :
    mask a x=((!a 0 || x 0) && mask (rest a) (rest x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mask,decide_eq_true_eq,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro f;exact ⟨by cases e : a 0;exact Or.inl rfl;exact Or.inr (f _ e),
      fun i => f i.succ⟩
  · rintro ⟨h,f⟩ i
    cases i using Fin.cases
    · grind
    · exact f _

def plus (x y : Row n) : Row n := fun i => x i ^^ y i

theorem plus_right (x y : Row n) : plus x (plus x y)=y := by
  funext i;unfold plus;cases x i <;> cases y i <;> rfl

theorem plus_cancel {x y z : Row n} (e : plus x y=plus x z) : y=z := by
  simpa only [plus_right] using congrArg (plus x) e

theorem same_head (x y : Row (n+1)) :
    x=y ↔ x 0=y 0 ∧ rest x=rest y := by
  constructor
  · rintro rfl;exact ⟨rfl,rfl⟩
  · rintro ⟨h,g⟩
    exact (head_rest x).symm.trans (by rw [h,g,head_rest])

theorem interval (x y : Row n) :
    parity (signs n) (fun b => mask b y && mask x b)=decide (y=x) := by
  induction n with
  | zero =>
    have e : y=x := funext (fun i => Fin.elim0 i)
    simp [signs,samples,par_cons,mask,e]
  | succ n ih =>
    have step (a : Bool) :
        parity ((signs n).map (push a)) (fun b => mask b y && mask x b)=
        (((!a || y 0) && (!x 0 || a)) && decide (rest y=rest x)) := by
      rw [par_map,← ih (rest x) (rest y),← par_mul]
      apply par_congr
      intro b _
      rw [mask_head,mask_head x,head_push,rest_push]
      ac_rfl
    rw [rows,par_append,step,step]
    have hh (a b r : Bool) :
        ((((!false || b) && (!a || false)) && r) ^^
        (((!true || b) && (!a || true)) && r))=(decide (b=a) && r) := by
      revert a b r;decide
    rw [hh]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,same_head (n:=n)]

end
end PathWeaverFormal.ParityFiber
