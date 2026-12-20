import PathWeaverFormal.Alternating.Palette

/-! A change of radix charged only to the inner palette. Equal inner tags put both extrapolates in the digit interval. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette MirrorDigitTransfer

variable {e J n B d U V D : Nat} {a b c : Nat}

def base (e : Nat) := 2*side e+1
def center (e : Nat) (z : Nat) : Int := (z:Int)-side e
def label (e : Nat) (x : Int) := join (short (e+1) e x) (short (e+1) e (-x))

theorem center_lt {z : Nat} (h : z<base e) : (center e z).natAbs≤side e := by
  unfold center;unfold base at h;omega

theorem tags_ok {x y : Int} (hx : x.natAbs≤side e) (hy : y.natAbs≤side e)
    (same : label e x=label e y) : (2*x-y).natAbs≤side e := by
  obtain ⟨u,v⟩ := join_inj same
  have l : e<e+1 := Nat.lt_succ_self _
  exact stay hx hy ⟨(short_exact l hx).symm.trans ((congrArg Fin.val u).trans (short_exact l hy)),
    (short_exact (z:=-x) l (by simpa using hx)).symm.trans
    ((congrArg Fin.val v).trans (short_exact (z:=-y) l (by simpa using hy)))⟩

private theorem units (h : a+c=2*b)
    (same : label e (center e (b%base e))=label e (center e (c%base e))) :
    a%(base e)+c%(base e)=2*(b%(base e)) ∧ a/base e+c/base e=2*(b/base e) := by
  let p := base e
  have pos : 0<p := Nat.succ_pos _
  have u := tags_ok (center_lt (Nat.mod_lt b pos)) (center_lt (Nat.mod_lt c pos)) same
  change (2*(((b%p:Nat):Int)-side e)-(((c%p:Nat):Int)-side e)).natAbs≤side e at u
  have eq : p=2*side e+1 := rfl
  have ha := Nat.mod_lt a pos
  have va := Nat.mod_add_div a p
  have vb := Nat.mod_add_div b p
  have vc := Nat.mod_add_div c p
  have f : a/p+c/p=2*(b/p) := by
    rcases Nat.lt_trichotomy (a/p+c/p) (2*(b/p)) with l|l|l
    · have t := Nat.mul_le_mul_left p l
      rw [Nat.mul_succ,Nat.mul_add,Nat.mul_left_comm p 2] at t
      omega
    · exact l
    · have t := Nat.mul_le_mul_left p l
      rw [Nat.mul_succ,Nat.mul_add,Nat.mul_left_comm p 2] at t
      omega
  have w := congrArg (p*·) f
  rw [Nat.mul_add,Nat.mul_left_comm p 2] at w
  exact ⟨by change a%p+c%p=2*(b%p);omega,f⟩

def part (e j : Nat) (z : Nat) := center e (digit (base e) j z)

theorem carry_free (h : a+c=2*b) (i : Nat)
    (same : ∀ j≤i, label e (part e j b)=label e (part e j c)) :
    part e i a+part e i c=2*part e i b := by
  induction i generalizing a b c with
  | zero =>
    have t := (units h (e:=e) (same 0 (Nat.le_refl _))).1
    simp only [part,center,digit]
    omega
  | succ i ih =>
    have t := (units h (e:=e) (same 0 (Nat.zero_le _))).2
    exact ih t (fun j hj => same (j+1) (Nat.succ_le_succ hj))

theorem pair_index (i : Fin (n*J)) : ∃ p : Fin n × Fin J, join p.1 p.2=i := by
  have u : 0<J := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  refine ⟨(⟨i.val/J,(Nat.div_lt_iff_lt_mul u).mpr i.isLt⟩,
    ⟨i.val%J,Nat.mod_lt _ u⟩),Fin.ext ?_⟩
  change i.val%J+i.val/J*J=i.val
  rw [Nat.mul_comm (i.val/J) J,Nat.mod_add_div]

noncomputable def split (e J B : Nat) (x : Point n) (i : Fin (n*J)) : Int :=
  let p := Classical.choose (pair_index i)
  part e p.2.val (x p.1+B).toNat

theorem split_join (e J B : Nat) (x : Point n) (i : Fin n) (j : Fin J) :
    split e J B x (join i j)=part e j.val (x i+B).toNat := by
  unfold split
  obtain ⟨a,b⟩ := join_inj (Classical.choose_spec (pair_index (join i j)))
  dsimp only
  rw [a,b]

theorem split_bounded (e J B : Nat) (x : Point n) : Inside (side e) (split e J B x) := by
  intro i
  obtain ⟨⟨p,j⟩,rfl⟩ := pair_index i
  rw [split_join]
  exact center_lt (BlockSelector.digitLt (Nat.succ_pos _) _ _)

theorem split_inj {x y : Point n} (hx : Inside B x) (hy : Inside B y)
    (top : 2*B<(base e)^J) (same : split e J B x=split e J B y) : x=y := by
  funext i
  have := hx i
  have := hy i
  have t : (x i+B).toNat=(y i+B).toNat := by
    apply BlockSelector.extDigits (p:=base e) (Nat.succ_pos _) J _ _ (by omega) (by omega)
    intro j hj
    have z := congrFun same (join i (⟨j,hj⟩ : Fin J))
    rw [split_join,split_join] at z
    unfold part center at z
    change (digit (base e) j (x i+B).toNat:Int)-_=(digit (base e) j (y i+B).toNat:Int)-_ at z
    omega
  omega


theorem split_mid {x y z : Point n} (hx : Inside B x) (hy : Inside B y) (hz : Inside B z)
    (line : ∀ i, x i+z i=2*y i)
    (same : ∀ i, label e (split e J B y i)=label e (split e J B z i)) (i : Fin (n*J)) :
    split e J B x i+split e J B z i=2*split e J B y i := by
  obtain ⟨⟨l,j⟩,rfl⟩ := pair_index i
  rw [split_join,split_join,split_join]
  apply carry_free
  · dsimp only
    have := line l
    have := hx l
    have := hy l
    have := hz l
    omega
  · intro r hr
    have h := same (join l (⟨r,Nat.lt_of_le_of_lt hr j.isLt⟩ : Fin J))
    rw [split_join,split_join] at h
    exact h

def markCost (D e : Nat) := ((e+1+4)*(e+1+4))^D

theorem change_base (dim : n*J=D) (top : 2*B<(base e)^J)
    (next : Palette D (side e) d U V) :
    Palette n B d U (markCost D e*V) := by
  subst D
  intro β xs X size h
  let Y x := split e J B (X x)
  obtain ⟨f,g,ok⟩ := next xs Y size (fun x _ => split_bounded e J B (X x))
  let k x := word (n*J) (fun i => label e (Y x i))
  refine ⟨f,fun x => join (k x) (g x),?_⟩
  intro w hw x hx y hy z hz line out inn
  obtain ⟨l,v⟩ := join_inj inn
  have eq := word_inj (n*J) l
  apply ok _ hw _ hx _ hy _ hz _ out v
  refine ⟨fun i => ⟨?_,?_⟩,fun t => line.2 (split_inj (h x hx) (h y hy) top t)⟩
  · exact split_mid (h w hw) (h x hx) (h y hy) (fun j => (line.1 j).1)
      (fun j => congrFun eq j) i
  · rw [Int.add_comm]
    exact split_mid (h z hz) (h y hy) (h x hx) (fun j => (Int.add_comm _ _).trans (line.1 j).2)
      (fun j => (congrFun eq j).symm) i

end PathWeaverFormal.Alternating
