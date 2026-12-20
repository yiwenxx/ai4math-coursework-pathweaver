import PathWeaverFormal.Alternating.ReverseTables

/-! An inner label forces a dense test at the first outer point. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette IsolatedSamples

variable {β : Type} {m n e r a C Q g d Z B H E s : Nat}

private def Named (a e Q r C : Nat) (code : Point n → Fin E)
    (x : Point n) (v : Board n H Z) (b : Fin (8*H) × Fin E) :=
  ∃ j : Fin Z, ∃ p, v b.1 j=some p ∧ near a e Q r (offset x p) ∧
    code (offset x p)=b.2 ∧
    ∀ l, holds (fun y => expanded a e Q r C (offset x y)) (v b.1 l) → j=l

private theorem named {x : Point n} {v : Board n H Z}
    (code : Point n → Fin E) (h : usable a e Q r C x v) :
    ∃ b, Named a e Q r C code x v b := by
  obtain ⟨i,j,⟨p,t,ne⟩,only⟩ := h.1
  exact ⟨(i,code (offset x p)),j,p,t,ne,rfl,only⟩

private theorem witness {w x y z : Point n} {v : Board n H Z} {b : Fin (8*H) × Fin E}
    {code : Point n → Fin E}
    (ext : ∀ x y, Inside (side e) x → Inside (side e) y → regular a e Q x →
      dist x y≤C*weight e → code x=code y → ∀ i, (2*x i-y i).natAbs≤side e)
    (line : Line w x y z) (lo : weight e≤dist x y) (hi : dist x y≤C*weight e)
    (hx : Named a e Q r C code x v b) (hy : Named a e Q r C code y v b)
    (safe : ¬danger e r y v) : danger e r w v := by
  obtain ⟨j,p,jp,hp,t,only⟩ := hx
  obtain ⟨l,q,lq,hq,u,_⟩ := hy
  have eq := only l ⟨q,lq,_,hq,by rw [offset_dist,LatticeNet.dist_comm];exact hi⟩
  subst l
  have ps := Option.some.inj (jp.symm.trans lq)
  subst q
  exact ⟨b.1,j,p,jp,detect line lo hp.2.1 hq.1
    (fun d => safe ⟨b.1,j,p,jp,d⟩)
    (ext _ _ hp.1 hq.1 hp.2.2 (by rw [offset_dist];exact hi) (t.trans u.symm))⟩

def reverseCost (m n g a C d s : Nat) :=
  (4^m*d)*(8*enlargement n a (ratio g) C*edgeCost n s a (ratio g) C)^m

theorem reverse_scale (xs : List β) (V : β → Cloud m n)
    (hn : 0<n) (hg : 0<g) (hs : e<s) (C : Nat) (dim : n≤2^(3*a)) (hd : 0<d)
    (size : 4*xs.length≤2^d) (room : 2*d≤2^(3*m)) (bounded : ∀ x ∈ xs, ∀ i, Inside B (V x i)) :
    ∃ (f : β → Fin (reverseCost m n g a C d s)) (tests : β → List (Fin m → Prop)),
      (∀ x ∈ xs, (tests x).length ≤ d) ∧
      ∀ w ∈ xs, ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, (∀ i, Line (V w i) (V x i) (V y i) (V z i)) →
        Dense g (Moderate C (weight e) (V x) (V y)) → f x=f y →
        ∃ P ∈ tests w, Dense g P ∧ ∀ i, P i → V x i≠V y i := by
  obtain ⟨r,Z,F,ok⟩ := tables xs V hn hg e C dim size room bounded
  obtain ⟨code,ext⟩ := edges hn hs a (ratio g) C
  have hp : 0<4^m*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hb : 0<8*enlargement n a (ratio g) C :=
    Nat.mul_pos (by decide) (enlargement_pos hn (ratio_pos _) _ _)
  let choose (x : β) := if h : x ∈ xs then Classical.choose (ok x h).1 else ⟨0,hp⟩
  have good (x) (hx : x ∈ xs) (i) : usable a e (ratio g) r C (V x i) (F (choose x) i) := by
    unfold choose
    rw [dite_eq_left hx]
    exact Classical.choose_spec (ok x hx).1 i
  let lab (x : β) (i : Fin m) :=
    if h : x ∈ xs then Classical.choose (named code (good x h i)) else (⟨0,hb⟩,⟨0,Nat.succ_pos _⟩)
  have prop (x) (hx : x ∈ xs) (i) :
      Named a e (ratio g) r C code (V x i) (F (choose x) i) (lab x i) := by
    unfold lab
    rw [dite_eq_left hx]
    exact Classical.choose_spec (named code (good x hx i))
  let f x := join (choose x) (word m (fun i => join (lab x i).1 (lab x i).2))
  let mark (x : β) (j : Fin (4^m*d)) (i : Fin m) := danger e r (V x i) (F j i)
  let indices x := (List.finRange (4^m*d)).filter (fun j =>
    @decide (Dense g (mark x j)) (propDecidable _))
  let tests x := (indices x).map (mark x)
  refine ⟨f,tests,?_,?_⟩
  · intro x hx
    unfold tests
    rw [List.length_map]
    exact Nat.le_of_lt (ok x hx).2
  intro w hw x hx y hy z line active eq
  obtain ⟨idEq,labEq⟩ := join_inj eq
  have dense : Dense g (mark w (choose x)) := by
    apply Nat.le_trans active
    apply Nat.mul_le_mul_left
    apply cnt_mono
    intro i _ hit
    obtain ⟨l,t⟩ := join_inj (congrFun (word_inj m labEq) i)
    have he : lab x i=lab y i := Prod.ext l t
    have u := prop x hx i
    rw [he,idEq] at u
    unfold mark
    rw [idEq]
    exact witness ext (line i) hit.1 hit.2 u (prop y hy i) (good y hy i).2
  refine ⟨_,List.mem_map.mpr ⟨choose x,List.mem_filter.mpr
    ⟨by simp,@decide_eq_true _ (propDecidable _) dense⟩,rfl⟩,dense,?_⟩
  intro i bad equal
  have same := line_equal (line i) equal
  unfold mark at bad
  rw [same] at bad
  exact (good x hx i).2 bad

#print axioms reverse_scale
end PathWeaverFormal.Alternating
