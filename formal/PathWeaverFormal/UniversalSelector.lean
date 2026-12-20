import PathWeaverFormal.SiftRectangles
import PathWeaverFormal.GridSelection

/-!
Universal (not necessarily nested) comparisons. The bipartite
orientation argument is from 555tery's research log 27, issue 135 in
quandle-orbit-series. Here one can also supply separate alphabets of
admissible query lists and keep their cardinalities in the estimate.
-/
namespace PathWeaverFormal.UniversalSelector
open Classical Sift FiniteTables Empirical Shell
variable {α β : Type} {m d e r s L R : Nat}

private theorem half_count {xs : List α} (ne : 0<xs.length) (f : α → Nat) {a : Nat}
    (h : ∀ x ∈ xs, a<2*f x) :
    xs.length*a < 2*total xs f := by
  have b : total xs (fun _ => a+1) ≤ total xs (fun x => 2*f x) :=
    sum_on _ _ _ (fun x hx => h x hx)
  rw [total_const,total_mul,Nat.mul_succ] at b
  omega

private theorem split (xs : List α) (ys : List β) (P : α → β → Prop)
    (a : 0<xs.length) (b : 0<ys.length) :
    (∃ x ∈ xs, 2*cnt ys (fun y => ¬P x y) ≤ ys.length) ∨
    (∃ y ∈ ys, 2*cnt xs (fun x => P x y) ≤ xs.length) := by
  apply Classical.byContradiction
  intro no
  have u := half_count a (fun x => cnt ys (fun y => ¬P x y)) (a:=ys.length)
    (fun x hx => Nat.lt_of_not_ge (fun h => no (Or.inl ⟨x,hx,h⟩)))
  have v := half_count b (fun y => cnt xs (fun x => P x y)) (a:=xs.length)
    (fun y hy => Nat.lt_of_not_ge (fun h => no (Or.inr ⟨y,hy,h⟩)))
  rw [Nat.mul_comm ys.length,← count_swap xs ys P] at v
  have z : total xs (fun x => cnt ys (fun y => ¬P x y)+cnt ys (P x))=xs.length*ys.length := by
    simp only [cnt_neg,total_const]
  rw [total_add] at z
  omega

theorem dominate (xs : List α) (ys : List β) (P : α → β → Prop)
    (a : xs.length<2^d) (b : ys.length<2^e) :
    (∃ vs : List α, vs.length≤e ∧ ∀ y ∈ ys, ∃ x ∈ vs, P x y) ∨
    (∃ ws : List β, ws.length≤d ∧ ∀ x ∈ xs, ∃ y ∈ ws, ¬P x y) := by
  induction t : d+e using Nat.strongRecOn generalizing xs ys d e with
  | ind t ih =>
    subst t
    by_cases u : xs.length=0
    · exact Or.inr ⟨[],by simp,by simp [List.eq_nil_of_length_eq_zero u]⟩
    by_cases v : ys.length=0
    · exact Or.inl ⟨[],by simp,by simp [List.eq_nil_of_length_eq_zero v]⟩
    rcases split xs ys P (by omega) (by omega) with ⟨x,hx,q⟩|⟨y,hy,q⟩
    · cases e with
      | zero => rw [Nat.pow_zero] at b;omega
      | succ e =>
        rw [Nat.pow_succ] at b
        let zs := pick ys (fun y => ¬P x y)
        have c : zs.length<2^e := by unfold zs;rw [length_pick];omega
        rcases ih (d+e) (by omega) xs zs a c rfl with ⟨vs,l,h⟩|⟨ws,l,h⟩
        · refine Or.inl ⟨x::vs,by simp [l],?_⟩
          intro z hz
          by_cases p : P x z
          · exact ⟨x,List.mem_cons_self ..,p⟩
          obtain ⟨i,hi,w⟩ := h z (picked.mpr ⟨hz,p⟩)
          exact ⟨i,List.mem_cons_of_mem _ hi,w⟩
        · exact Or.inr ⟨ws,l,h⟩
    · cases d with
      | zero => rw [Nat.pow_zero] at a;omega
      | succ d =>
        rw [Nat.pow_succ] at a
        let zs := pick xs (fun x => P x y)
        have c : zs.length<2^d := by unfold zs;rw [length_pick];omega
        rcases ih (d+e) (by omega) zs ys c b rfl with ⟨vs,l,h⟩|⟨ws,l,h⟩
        · exact Or.inl ⟨vs,l,h⟩
        · refine Or.inr ⟨y::ws,by simp [l],?_⟩
          intro z hz
          by_cases p : P z y
          · obtain ⟨i,hi,w⟩ := h z (picked.mpr ⟨hz,p⟩)
            exact ⟨i,List.mem_cons_of_mem _ hi,w⟩
          exact ⟨y,List.mem_cons_self ..,p⟩

abbrev Input (m : Nat) := Fin m → Prop
noncomputable def count (X : Input m) := cnt (List.finRange m) X

private theorem one (x : Fin m) : count (fun i => i=x)=1 := by
  have eq : pick (List.finRange m) (fun i => i=x)=[x] := by
    have n := nodup_pick (fun i => i=x) (List.nodup_finRange m)
    have h : x ∈ pick (List.finRange m) (fun i => i=x) := picked.mpr ⟨by simp,rfl⟩
    have l := List.Nodup.length_le_of_subset n (l₂:=[x])
      (fun i hi => List.mem_singleton.mpr (picked.mp hi).2)
    obtain ⟨u,v,s⟩ := List.append_of_mem h
    rw [s,List.length_append,List.length_cons,List.length_singleton] at l
    rw [s,List.eq_nil_of_length_eq_zero (by omega : u.length=0),
      List.eq_nil_of_length_eq_zero (by omega : v.length=0)]
    rfl
  exact congrArg List.length eq

theorem complete (X : Input m) (u : count X≤r) (hm : r≤m) :
    ∃ Y : Input m, count Y=r ∧ ∀ i, X i → Y i := by
  induction k : r-count X using Nat.strongRecOn generalizing X with
  | ind k ih =>
    subst k
    by_cases h : count X=r
    · exact ⟨X,h,fun _ hx => hx⟩
    have v : ∃ x, ¬X x := by
      apply Classical.byContradiction
      intro no
      have e : count X=m := by
        unfold count
        rw [cnt_congr _ (Q:=fun _ => True) (fun i _ =>
          ⟨fun _ => trivial,fun _ => Classical.byContradiction (fun p => no ⟨i,p⟩)⟩),
          cnt_const,ite_true,List.length_finRange]
      omega
    obtain ⟨x,hx⟩ := v
    let U : Input m := fun i => X i ∨ i=x
    have e : count U=count X+1 := by
      rw [← one x]
      exact cnt_pieces (fun _ => Iff.rfl) (fun i hi he => hx (he ▸ hi))
    obtain ⟨Y,c,l⟩ := ih (r-count U) (by omega) U (by omega) rfl
    exact ⟨Y,c,fun i hi => l i (Or.inl hi)⟩

private theorem absorb (vs : List α) (f : α → Fin L → Fin m)
    (h : vs.length*L≤r) (hm : r≤m) :
    ∃ X : Input m, count X=r ∧ ∀ v ∈ vs, ∀ i, X (f v i) := by
  let P := fun v x => ∃ i ∈ List.finRange L, x=f v i
  have a (v) : 1*count (P v)≤L := by
    have b := cnt_union (List.finRange m) (List.finRange L) (fun i x => x=f v i)
      (a:=1) (b:=1) (fun i _ => by rw [Nat.one_mul];exact Nat.le_of_eq (one _))
    rw [List.length_finRange,Nat.mul_one] at b
    exact b
  have z := cnt_union (List.finRange m) vs P (a:=1) (b:=L) (fun v _ => a v)
  rw [Nat.one_mul] at z
  obtain ⟨X,t,p⟩ := complete _ (Nat.le_trans z h) hm
  exact ⟨X,t,fun v hv i => p _ ⟨v,hv,i,List.mem_finRange _,rfl⟩⟩

/-- X and Z are independent. The comparison is X versus the complement
of Z, so a witness is an index outside both small sets. -/
def Works (r s : Nat) (F : Input m → Fin L → Fin m) (G : Input m → Fin R → Fin m) :=
  ∀ X Z, count X=r → count Z=s →
    (∃ i, ¬X (F X i) ∧ ¬Z (F X i)) ∨ (∃ j, ¬X (G Z j) ∧ ¬Z (G Z j))

theorem labels (xs : List α) (ys : List β)
    (a : Input m → α) (b : Input m → β)
    (f : α → Fin L → Fin m) (g : β → Fin R → Fin m)
    (lx : xs.length<2^d) (ly : ys.length<2^e)
    (hr : r≤m) (hs : s≤m)
    (left : ∀ X, count X=r → a X ∈ xs) (right : ∀ Z, count Z=s → b Z ∈ ys)
    (ok : Works r s (f ∘ a) (g ∘ b)) :
    s<e*L ∨ r<d*R := by
  let P (v : α) (w : β) := ∃ X : Input m, count X=r ∧ a X=v ∧ ∀ j, X (g w j)
  have miss (X Z) (u : count X=r) (v : count Z=s)
      (h : ∀ j, X (g (b Z) j)) (k : ∀ i, Z (f (a X) i)) : False := by
    rcases ok X Z u v with ⟨i,_,p⟩|⟨j,p,_⟩
    · exact p (k i)
    · exact p (h j)
  apply Classical.byContradiction
  intro no
  rcases dominate xs ys P lx ly with ⟨vs,l,h⟩|⟨ws,l,h⟩
  · obtain ⟨Z,c,t⟩ := absorb vs f (Nat.le_trans (Nat.mul_le_mul_right L l) (by omega)) hs
    obtain ⟨v,hv,X,u,eq,k⟩ := h _ (right Z c)
    exact miss X Z u c k (eq.symm ▸ t v hv)
  · obtain ⟨X,c,t⟩ := absorb ws g (Nat.le_trans (Nat.mul_le_mul_right R l) (by omega)) hr
    obtain ⟨w,hw,k⟩ := h _ (left X c)
    exact k ⟨X,c,rfl,t w hw⟩

theorem product {F : Input m → Fin L → Fin m} {G : Input m → Fin R → Fin m}
    (hr : r≤m) (hs : s≤m) (ok : Works r s F G) :
    s<(R*(m.log2+1)+1)*L ∨ r<(L*(m.log2+1)+1)*R := by
  have small (k : Nat) : (samples (List.finRange m) k).length<2^(k*(m.log2+1)+1) := by
    rw [length_samples,List.length_finRange]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) k)
    rw [← Nat.pow_mul,Nat.mul_comm _ k]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact labels _ _ F G id id (small L) (small R) hr hs
    (fun _ _ => mem_samples.mpr (fun _ => List.mem_finRange _))
    (fun _ _ => mem_samples.mpr (fun _ => List.mem_finRange _)) ok

open GridSelection
variable {J D : Nat}

private noncomputable def edge (J : Nat) (X : Input m) (i : Fin m) : Fin (J+1) :=
  if X i then ⟨J,by omega⟩ else ⟨0,by omega⟩

private theorem edge_height (X : Input m) (is : List (Fin m)) :
    height (edge J X) is=cnt is X*J := by
  induction is with
  | nil => simp [height,cnt]
  | cons i is ih =>
    rw [height_cons,cnt_cons,ih]
    by_cases h : X i
    · simp [edge,h,Nat.add_mul,Nat.add_comm]
    · simp [edge,h]

theorem tolerant {T : (Fin m → Fin (J+1)) → Fin L → Fin m} (ok : Tolerant T D)
    (j : 4≤J) (p : 2*D≤m) : m/4 < (L*(m.log2+1)+1)*L := by
  let F : Input m → Fin L → Fin m := fun X => T (edge J X)
  let G : Input m → Fin L → Fin m := fun Z => T (edge J (fun i => ¬Z i))
  have works : Works (m/4) (m/4) F G := by
    intro X Z u v
    apply Classical.byContradiction
    intro no
    have test (i : Fin m) (w : X i ∨ Z i) :
        (edge J (fun i => ¬Z i) i).val ≤ (edge J X i).val+1 := by
      by_cases a : X i <;> by_cases b : Z i <;> simp [edge,a,b] <;> grind
    have l : ∀ k, X (F X k) ∨ Z (F X k) :=
      fun k => Classical.byContradiction (fun miss => no (Or.inl ⟨k,by grind,by grind⟩))
    have r : ∀ k, X (G Z k) ∨ Z (G Z k) :=
      fun k => Classical.byContradiction (fun miss => no (Or.inr ⟨k,by grind,by grind⟩))
    have c := ok (edge J X) (edge J (fun i => ¬Z i))
      (fun k => test _ (l k)) (fun k => test _ (r k))
    rw [edge_height,edge_height] at c
    have e := cnt_neg (List.finRange m) Z
    rw [List.length_finRange] at e
    unfold count at u v
    have a : m/4+(m-2*(m/4))≤cnt (List.finRange m) (fun i => ¬Z i) := by omega
    have q := Nat.mul_le_mul_right J a
    rw [Nat.add_mul] at q
    have := Nat.mul_le_mul_left (m-2*(m/4)) j
    rw [u] at c
    omega
  exact (product (by omega) (by omega) works).elim id id

#print axioms labels
#print axioms product
#print axioms tolerant
end PathWeaverFormal.UniversalSelector
