import PathWeaverFormal.Alternating.Outpost

/-! The inner code is fixed before choosing the outer tables. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette ShellTables

namespace Routes
variable {α β : Type} {m n d s g u U V w Q R t k B H D : Nat}

structure Attempt (β : Type) (U w : Nat) where
  tag : β → Fin U
  good : β → Prop
  test : β → Fin w → Prop

def Valid (xs : List β) (L : Rel β) (G : β → Fin w → Fin V) (g : Nat)
    (a : Attempt β U w) : Prop :=
  (∀ b, Dense g (a.test b)) ∧
    ∀ x ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs, L x b c z →
      a.good x → a.good z → a.tag x=a.tag z → ∀ i, a.test b i → G b i≠G c i

def Bundle (xs : List β) (L : Rel β) (U V w g Q R : Nat) : Prop :=
  ∃ G : β → Fin w → Fin V, ∀ ys : List β, ys ⊆ xs →
    ∃ a : Attempt β U w, Q*cnt ys (fun x => ¬a.good x) ≤ R*ys.length ∧ Valid xs L G g a

def Offers (D B d U V w g Q R : Nat) : Prop :=
  ∀ ⦃β : Type⦄ (xs : List β) (X : β → Point D), 4*xs.length≤2^d →
    (∀ x ∈ xs, Inside B (X x)) → Bundle xs (aligned X) U V w g Q R

variable {xs : List β} {L : Rel β}

theorem cover {A : Type} (good : A → β → Prop) (ok : A → Prop)
    (one : ∀ ys : List β, ys ⊆ xs → ∃ a, 2*cnt ys (fun x => ¬good a x) ≤ ys.length ∧ ok a)
    (ys : List β) (hy : ys ⊆ xs) (d : Nat) (small : ys.length<2^d) :
    ∃ a : Fin d → A, (∀ i, ok (a i)) ∧ ∀ x ∈ ys, ∃ i, good (a i) x := by
  induction d generalizing ys with
  | zero =>
    have nil : ys=[] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at small;omega)
    exact ⟨Fin.elim0,fun i => i.elim0,by simp [nil]⟩
  | succ d ih =>
    obtain ⟨a,le,valid⟩ := one ys hy
    let zs := ys.filter (fun x => @decide (¬good a x) (propDecidable _))
    have hs : zs ⊆ xs := fun _ h => hy (List.mem_filter.mp h).1
    change 2*zs.length≤ys.length at le
    rw [Nat.pow_succ] at small
    obtain ⟨b,all,hit⟩ := ih zs hs (by omega)
    refine ⟨Fin.cases a b,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact valid
      | succ j => exact all j
    · intro x hx
      by_cases h : good a x
      · exact ⟨0,h⟩
      obtain ⟨j,hj⟩ := hit x (List.mem_filter.mpr ⟨hx,@decide_eq_true _ (propDecidable _) h⟩)
      exact ⟨j.succ,hj⟩

theorem Bundle.pairing (h : Bundle xs L U V w g Q R) (hq : 0<Q) (halfway : 2*R≤Q)
    (hw : 0<w) (hg : 0<g) (hd : 0<d) (size : 4*xs.length≤2^d) (few : 2*d≤2^u) :
    Pairing xs L (d*U) ((w*V)^(g*u)) := by
  obtain ⟨G,one⟩ := h
  have step (ys : List β) (sub : ys ⊆ xs) : ∃ a : Attempt β U w,
      2*cnt ys (fun x => ¬a.good x)≤ys.length ∧ Valid xs L G g a := by
    obtain ⟨a,le,ok⟩ := one ys sub
    refine ⟨a,Nat.le_of_mul_le_mul_left ?_ hq,ok⟩
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 le)
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ halfway)
  have := Nat.pow_pos (by decide : 0<2) (n := d)
  obtain ⟨A,valid,all⟩ := cover _ _ step xs (fun _ h => h) d (by omega)
  let j x := if h : x ∈ xs then Classical.choose (all x h) else ⟨0,hd⟩
  have ok (x) (hx : x ∈ xs) : (A (j x)).good x := by
    unfold j
    rw [dite_eq_left hx]
    exact Classical.choose_spec (all x hx)
  have hit (x : β) : ∃ ids : Fin (g*u) → Fin w, ∀ i, ∃ l, (A i).test x (ids l) := by
    obtain ⟨ids,le⟩ := hitting hw hg ((List.finRange d).map (fun i => (A i).test x))
      (by simpa using few : 2*((List.finRange d).map (fun i => (A i).test x)).length≤2^u)
    exact ⟨ids,fun i => le _ (List.mem_map.mpr ⟨i,by simp,rfl⟩) ((valid i).1 x)⟩
  let ids x := Classical.choose (hit x)
  refine ⟨fun x => join (j x) ((A (j x)).tag x),
    fun x => word (g*u) (fun l => join (ids x l) (G x (ids x l))),?_⟩
  intro x hx b hb c hc z hz line eq same
  obtain ⟨h₁,h₂⟩ := join_inj eq
  obtain ⟨l,hl⟩ := Classical.choose_spec (hit b) (j x)
  obtain ⟨index,val⟩ := join_inj (congrFun (word_inj (g*u) same) l)
  rw [← index] at val
  apply (valid (j x)).2 _ hx _ hb _ hc _ hz line (ok x hx) _ _ _ hl val
  · rw [h₁];exact ok z hz
  · rw [h₂,h₁]

theorem Offers.finish (h : Offers D B d U V w g Q R) (hq : 0<Q) (halfway : 2*R≤Q)
    (hw : 0<w) (hg : 0<g) (hd : 0<d) (few : 2*d≤2^u) :
    Palette D B d (d*U) ((w*V)^(g*u)) :=
  fun ⦃_⦄ xs X size bound => (h xs X size bound).pairing hq halfway hw hg hd size few

theorem all_dense (w : Nat) (hg : 0<g) : Dense g (fun _ : Fin w => True) := by
  unfold Dense
  simp only [cnt_const,ite_true,List.length_finRange]
  exact Nat.le_mul_of_pos_left _ hg

theorem terminal (D B d w Q R : Nat) (hg : 0<g) :
    Offers D B d 1 ((2*B+1)^D) w g Q R := by
  intro β xs X _ bound
  refine ⟨fun x _ => encode B (X x),?_⟩
  intro ys _
  refine ⟨⟨fun _ => ⟨0,by decide⟩,fun _ => True,fun _ _ => True⟩,?_,fun _ => all_dense w hg,?_⟩
  · simp [cnt_const]
  intro a _ b hb c hc z _ line _ _ _ _ _ eq
  exact line.2 (decode (bound b hb) (bound c hc) eq)

theorem Offers.relax {U' V' B' R' : Nat} (h : Offers D B d U V w g Q R)
    (b : B'≤B) (x : U≤U') (y : V≤V') (r : R≤R') :
    Offers D B' d U' V' w g Q R' := by
  intro β xs X size bound
  obtain ⟨G,ok⟩ := h xs X size (fun z hz i => Nat.le_trans (bound z hz i) b)
  refine ⟨fun p i => (G p i).castLE y,?_⟩
  intro ys sub
  obtain ⟨a,le,dense,valid⟩ := ok ys sub
  refine ⟨⟨fun p => (a.tag p).castLE x,a.good,a.test⟩,Nat.le_trans le (Nat.mul_le_mul_right _ r),
    dense,?_⟩
  intro p hp l hl c hc z hz line pa za eq i hit same
  exact valid _ hp _ hl _ hc _ hz line pa za (Fin.ext (congrArg (@Fin.val U') eq))
    i hit (Fin.ext (congrArg (@Fin.val V') same))

theorem Offers.change_base {e J : Nat} (dim : n*J=D) (top : 2*B<(base e)^J)
    (next : Offers D (side e) d U V w g Q R) :
    Offers n B d U (markCost D e*V) w g Q R := by
  subst D
  intro β xs X size h
  let Y x := split e J B (X x)
  obtain ⟨G,valid⟩ := next xs Y size (fun x _ => split_bounded e J B (X x))
  let code x := word (n*J) (fun i => label e (Y x i))
  refine ⟨fun x i => join (code x) (G x i),?_⟩
  intro ys sub
  obtain ⟨a,le,dense,ok⟩ := valid ys sub
  refine ⟨a,le,dense,?_⟩
  intro p hp x hx y hy z hz line pa za out l test inn
  obtain ⟨same,v⟩ := join_inj inn
  have eq := word_inj (n*J) same
  apply ok _ hp _ hx _ hy _ hz _ pa za out l test v
  refine ⟨fun i => ⟨?_,?_⟩,fun t => line.2 (split_inj (h x hx) (h y hy) top t)⟩
  · exact split_mid (h p hp) (h x hx) (h y hy) (fun j => (line.1 j).1)
      (fun j => congrFun eq j) i
  · rw [Int.add_comm]
    exact split_mid (h z hz) (h y hy) (h x hx) (fun j => (Int.add_comm _ _).trans (line.1 j).2)
      (fun j => (congrFun eq j).symm) i

end Routes
end PathWeaverFormal.Alternating

