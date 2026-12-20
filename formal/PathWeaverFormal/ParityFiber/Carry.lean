import PathWeaverFormal.ParityFiber.Product

/-!
A cyclic four-term progression in the digit cube. A discrepancy is
counted if either midpoint identity fails over the ordinary integers.
It suffices to test progressions with one coordinate of order four.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

abbrev Word (n p : Nat) := Fin n → Fin p

def Exact (a b c d : Nat) := a+c=2*b ∧ b+d=2*c
def Distinct4 (a b c d : Nat) :=
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

def Cyclic {p : Nat} (a b c d : Word n p) :=
  ∀ i, ((a i).val+(c i).val)%p=(2*(b i).val)%p ∧
    ((b i).val+(d i).val)%p=(2*(c i).val)%p

def Proper {p : Nat} (a b c d : Word n p) :=
  ∃ i, Distinct4 (a i).val (b i).val (c i).val (d i).val

def defects {p : Nat} (a b c d : Word n p) :=
  cnt (ind n) (fun i => ¬Exact (a i).val (b i).val (c i).val (d i).val)

def digit (a b : Bool) : Nat := a.toNat+2*b.toNat
def outer (a b : Bool) : Prop := a=b
def edge (x u : Row n) := cnt (ind n) (fun i => outer (x i) (u i))

def embed (hm : 0<m) (x u : Row n) : Word n (4*m) :=
  fun i => ⟨digit (x i) (u i)*m,Nat.mul_lt_mul_of_pos_right
    (by unfold digit;cases x i <;> cases u i <;> decide) hm⟩

theorem cyclic (hm : 0<m) (x y u v : Row n) :
    Cyclic (embed hm x u) (embed hm y v)
      (embed hm x (plus u (plus x y))) (embed hm y (plus v (plus x y))) := by
  intro i
  have basic (a b c d : Bool) :
      (digit a c+digit a (c ^^ (a ^^ b)))%4=(2*digit b d)%4 ∧
      (digit b d+digit b (d ^^ (a ^^ b)))%4=(2*digit a (c ^^ (a ^^ b)))%4 := by
    revert a b c d;decide
  have e := basic (x i) (y i) (u i) (v i)
  simp only [embed,plus,← Nat.add_mul,← Nat.mul_assoc,Nat.mul_mod_mul_right,e.1,e.2,and_self]

theorem proper (hm : 0<m) (x y u v : Row n) (ne : x≠y) :
    Proper (embed hm x u) (embed hm y v)
      (embed hm x (plus u (plus x y))) (embed hm y (plus v (plus x y))) := by
  have diff : ∃ i, x i≠y i := Classical.byContradiction
    (fun no => ne (funext (fun i => Classical.byContradiction (fun g => no ⟨i,g⟩))))
  obtain ⟨i,hi⟩ := diff
  refine ⟨i,?_⟩
  have base (a b c d : Bool) (h : a≠b) :
      Distinct4 (digit a c) (digit b d) (digit a (c ^^ (a ^^ b))) (digit b (d ^^ (a ^^ b))) := by
    unfold Distinct4;revert a b c d;decide
  have mul {a b : Nat} (g : a≠b) : a*m≠b*m := fun e => g (Nat.mul_right_cancel hm e)
  obtain ⟨a,b,c,d,e,f⟩ := base (x i) (y i) (u i) (v i) hi
  exact ⟨mul a,mul b,mul c,mul d,mul e,mul f⟩

theorem one_digit (hm : 0<m) (a b c d : Bool) :
    let u := c ^^ (a ^^ b)
    let v := d ^^ (a ^^ b)
    2*(if (a ^^ b)=true then 1 else 0)+(if outer a u then 1 else 0)+(if outer b d then 1 else 0) ≤
      (if outer a c then 1 else 0)+(if outer b v then 1 else 0)+
      4*(if ¬Exact (digit a c*m) (digit b d*m) (digit a u*m) (digit b v*m) then 1 else 0) := by
  dsimp only [Exact,outer,digit]
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> split <;> omega

theorem balance (hm : 0<m) (x y u v : Row n) :
    let u' := plus u (plus x y)
    let v' := plus v (plus x y)
    2*weight (plus x y) + edge x u' + edge y v ≤ edge x u + edge y v' +
      4*defects (embed hm x u) (embed hm y v) (embed hm x u') (embed hm y v') := by
  dsimp only [weight,edge,defects,embed,plus]
  generalize ind n = xs
  induction xs with
  | nil => simp [cnt]
  | cons i xs ih =>
    simp only [cnt_cons]
    have z := one_digit hm (x i) (y i) (u i) (v i)
    dsimp only at z
    by_cases e : ¬Exact (digit (x i) (u i)*m) (digit (y i) (v i)*m)
        (digit (x i) (u i ^^ (x i ^^ y i))*m) (digit (y i) (v i ^^ (x i ^^ y i))*m) <;>
      simp [e] at ih z ⊢ <;> omega

/-- Even permitting one exceptional coordinate in 4096 still costs
exponentially many tags. Only order-four steps are used. -/
theorem carry_barrier (hm : 0<m) (c : Word n (4*m) → Fin k)
    (guard : ∀ a b z d, Cyclic a b z d → Proper a b z d →
      c a=c z → c b=c d → 4096*defects a b z d ≤ n) :
    2^n ≤ k^121 := by
  apply exponential
  refine ⟨Fin k,List.finRange k,fun x u => c (embed hm x u),edge,
    List.length_finRange,fun _ _ => List.mem_finRange _,
    fun x u => Nat.le_trans (cnt_le ..) (Nat.le_of_eq (ind_len _)),?_⟩
  intro x y u v h1 h2
  by_cases e : x=y
  · subst y
    have zero (t : Row n) : plus t (plus x x)=t := by funext i;simp [plus]
    rw [zero,zero]
    simp [weight,plus,cnt_const]
  have q := guard _ _ _ _ (cyclic hm x y u v) (proper hm x y u v e) h1 h2
  have g := balance hm x y u v
  dsimp only at g
  omega

theorem alternating (hm : 0<m) (c : Word n (4*m) → Fin k)
    (guard : ∀ a b z d, Cyclic a b z d → Proper a b z d → c a=c z → c b≠c d) :
    2^n ≤ k^121 :=
  carry_barrier hm c (fun a b z d e p u v => (guard a b z d e p u v).elim)

#print axioms carry_barrier
#print axioms alternating

end
end PathWeaverFormal.ParityFiber
