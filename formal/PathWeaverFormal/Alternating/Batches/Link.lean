import PathWeaverFormal.Alternating.Batches.Sum

/-! The state passed from one batch of levels to the preceding batch.
The inner answer depends only on the input vector and the question. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread 

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {b w' g' U' V' R' : Nat}

def Output (D B U V w g Q R : Nat) : Prop :=
  ∃ I : Point D → Fin w → Fin V, ∀ xs : List (Point D), (∀ x∈xs, Inside B x) →
    ∃ A : Attempt (Point D) U w, Q*cnt xs (fun x => ¬A.good x)≤R*xs.length ∧
      (∀ x, Dense g (A.test x)) ∧
      ∀ a x y z, Inside B a → Inside B x → Inside B y → Inside B z →
        Line a x y z → x≠y → A.good a → A.good z → A.tag a=A.tag z →
        ∀ i, A.test x i → I x i≠I y i

theorem Output.offer (h : Output D B U V w g Q R) : Offers D B d U V w g Q R := by
  obtain ⟨I,valid⟩ := h
  intro β xs X _ bound
  refine ⟨fun x => I (X x),?_⟩
  intro ys hy
  obtain ⟨A,bad,dense,work⟩ := valid (ys.map X) (by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact bound _ (hy hx))
  rw [cnt_map,List.length_map] at bad
  refine ⟨⟨A.tag ∘ X,A.good ∘ X,A.test ∘ X⟩,bad,fun x => dense (X x),?_⟩
  intro a ha x hx y hy z hz line
  exact work _ _ _ _ (bound _ ha) (bound _ hx) (bound _ hy) (bound _ hz) line.1 line.2

theorem at_leaf (D B Q : Nat) : Output D B 1 ((2*B+1)^D) 1 1 Q 0 := by
  refine ⟨fun x _ => encode B x,?_⟩
  intro xs _
  refine ⟨⟨fun _ => ⟨0,by decide⟩,fun _ => True,fun _ _ => True⟩,
    by simp [cnt_const],fun _ => all_dense 1 (by decide),?_⟩
  intro a x y z _ hx hy _ _ ne _ _ _ _ _ eq
  exact ne (decode hx hy eq)

theorem Output.relax (h : Output D B U V w g Q R) (x : U≤U') (y : V≤V')
    (r : R≤R') (p : g≤g') :
    Output D B U' V' w g' Q R' := by
  obtain ⟨I,ok⟩ := h
  refine ⟨fun a i => (I a i).castLE y,?_⟩
  intro xs hx
  obtain ⟨A,bad,dense,t⟩ := ok xs hx
  refine ⟨⟨fun a => (A.tag a).castLE x,A.good,A.test⟩,Nat.le_trans bad (Nat.mul_le_mul_right _ r),
    fun a => Nat.le_trans (dense a) (Nat.mul_le_mul_right _ p),?_⟩
  intro a l c z ha hl hc hz ln ne pa pz eq i hit same
  exact t _ _ _ _ ha hl hc hz ln ne pa pz (Fin.ext (congrArg (@Fin.val U') eq))
    i hit (Fin.ext (congrArg (@Fin.val V') same))

theorem Tracked.link (p : Tracked D B n b U V w (2^h) Q R)
    (q : Output n b U' V' w' g' Q R') (pw : 0<w) (pv : 0<V) :
    Output D B (U*U'^w) (combine h V V') (packSize w h*w') ((h+1)*8*g') Q (R+w*R') := by
  obtain ⟨Y,I,bd,ok⟩ := p
  obtain ⟨J,child⟩ := q
  refine ⟨fun x i => message pw pv (I x) (fun j => J (Y x j)) (unpair i).1 (unpair i).2,?_⟩
  intro xs hx
  obtain ⟨A,bad,dense,force⟩ := ok xs hx
  have sub (i : Fin w) := child (xs.map (fun x => Y x i)) (by
    intro v hv
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp hv
    exact bd x (hx x e) i)
  let C i := Classical.choose (sub i)
  have prop i := Classical.choose_spec (sub i)
  let test (x : Point D) (i : Fin (packSize w h*w')) :=
    ticket pw (A.test x) (fun j => (C j).test (Y x j)) (unpair i).1 (unpair i).2
  refine ⟨⟨fun x => join (A.tag x) (childTag Y C x),
    fun x => A.good x ∧ ∀ i, (C i).good (Y x i),test⟩,
    both _ _ _ bad (children Y C (fun i => (prop i).1)),
    fun x => ticket_dense pw (dense x) (fun j => (prop j).2.1 _),?_⟩
  intro a x y z ha px py hz ln ne ga gz eq i hit
  obtain ⟨outer,more⟩ := join_inj eq
  have good := force _ _ _ _ ha px py hz ln ne ga.1 gz.1 outer
  refine distinguish pw pv (P:=A.test x) (T:=fun j => (C j).test (Y x j))
    (a:=(unpair i).1) (l:=(unpair i).2) ?_ ?_ hit
  · intro j same onPath
    obtain ⟨line,v⟩ := (good j same).1 onPath
    exact (prop j).2.2 _ _ _ _ (bd a ha j) (bd x px j) (bd y py j) (bd z hz j)
      line v (ga.2 j) (gz.2 j) (congrFun (word_inj w more) j)
  · intro j same offPath l
    exact congrArg (fun v => J v l) ((good j same).2 offPath)

end
end Batches
end PathWeaverFormal.Alternating
