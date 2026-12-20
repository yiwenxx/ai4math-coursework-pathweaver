import PathWeaverFormal.Alternating.Batches.Track

/-! Composition of exact path tests within a batch. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread 

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {b b' n' U' V' w' g' R' : Nat}

theorem Tracked.relax (h : Tracked D B n b U V w g Q R)
    (x : U≤U') (y : V≤V') (r : R≤R') (p : g≤g') :
    Tracked D B n b U' V' w g' Q R' := by
  obtain ⟨Y,I,bd,ok⟩ := h
  refine ⟨Y,fun a i => (I a i).castLE y,bd,?_⟩
  intro xs hx
  obtain ⟨A,bad,dense,t⟩ := ok xs hx
  refine ⟨⟨fun a => (A.tag a).castLE x,A.good,A.test⟩,Nat.le_trans bad (Nat.mul_le_mul_right _ r),
    fun a => Nat.le_trans (dense a) (Nat.mul_le_mul_right _ p),?_⟩
  intro a l c z ha hl hc hz ln ne pa pz eq i same
  exact t _ _ _ _ ha hl hc hz ln ne pa pz (Fin.ext (congrArg (@Fin.val U') eq))
    i (Fin.ext (congrArg (@Fin.val V') same))

theorem children {D : Nat} {β : Type} {xs : List β} {Q R : Nat}
    (Y : β → Fin w → Point D)
    (test : Fin w → Attempt (Point D) U w')
    (bad : ∀ i, Q*cnt (xs.map (fun x => Y x i)) (fun x => ¬(test i).good x)≤
      R*(xs.map (fun x => Y x i)).length) :
    Q*cnt xs (fun x => ¬∀ i, (test i).good (Y x i)) ≤ w*R*xs.length := by
  apply joint
  intro i
  simpa only [cnt_map,List.length_map] using bad i

def childTag (Y : β → Fin w → Point n) (test : Fin w → Attempt (Point n) U w') (x : β) :=
  word w (fun i => (test i).tag (Y x i))

theorem Tracked.compose (p : Tracked D B n b U V w g Q R)
    (q : Tracked n b n' b' U' V' w' g' Q R') :
    Tracked D B n' b' (U*U'^w) (V*V') (w*w') (g*g') Q (R+w*R') := by
  obtain ⟨Y,I,bd,ok⟩ := p
  obtain ⟨Z,J,bz,child⟩ := q
  refine ⟨fun x i => Z (Y x (unpair i).1) (unpair i).2,
    fun x i => join (I x (unpair i).1) (J (Y x (unpair i).1) (unpair i).2),
    fun x hx _ => bz _ (bd x hx _) _,?_⟩
  intro xs hx
  obtain ⟨A,bad,dense,force⟩ := ok xs hx
  have sub (i : Fin w) := child (xs.map (fun x => Y x i)) (by
    intro v hv
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp hv
    exact bd x (hx x e) i)
  let C i := Classical.choose (sub i)
  have prop i := Classical.choose_spec (sub i)
  let test (x : Point D) (i : Fin (w*w')) :=
    A.test x (unpair i).1 ∧ (C (unpair i).1).test (Y x (unpair i).1) (unpair i).2
  refine ⟨⟨fun x => join (A.tag x) (childTag Y C x),
    fun x => A.good x ∧ ∀ i, (C i).good (Y x i),test⟩,
    both _ _ _ bad (children Y C (fun i => (prop i).1)),
    fun x => whole _ (fun j => (C j).test (Y x j)) (dense x) (fun j => (prop j).2.1 _),?_⟩
  intro a x y z ha px py hz ln ne ga gz eq i same
  obtain ⟨outer,more⟩ := join_inj eq
  obtain ⟨inner,less⟩ := join_inj same
  have good := force _ _ _ _ ha px py hz ln ne ga.1 gz.1 outer _ inner
  let l := (unpair i).1
  by_cases hit : A.test x l
  · obtain ⟨line,v⟩ := good.1 hit
    have e := (prop l).2.2 _ _ _ _ (bd a ha l) (bd x px l) (bd y py l) (bd z hz l)
      line v (ga.2 l) (gz.2 l) (congrFun (word_inj w more) l) (unpair i).2 less
    exact ⟨fun u => e.1 u.2,fun u => e.2 (fun v => u ⟨hit,v⟩)⟩
  exact ⟨fun u => False.elim (hit u.1),fun _ =>
    congrArg (fun v => Z v (unpair i).2) (good.2 hit)⟩

end
end Batches
end PathWeaverFormal.Alternating
