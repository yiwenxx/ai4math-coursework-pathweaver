import PathWeaverFormal.Alternating.Batches.Polynomial

/-! A path remembers its carry guards. Once they agree, the test is
equivalent to a nonzero projected difference, including on unmarked paths. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread 

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {b E : Nat}

def Tracked (D B n b U V w g Q R : Nat) : Prop :=
  ∃ (Y : Point D → Fin w → Point n) (I : Point D → Fin w → Fin V),
    (∀ x, Inside B x → ∀ i, Inside b (Y x i)) ∧
    ∀ xs : List (Point D), (∀ x∈xs, Inside B x) →
    ∃ A : Attempt (Point D) U w, Q*cnt xs (fun x => ¬A.good x)≤R*xs.length ∧
      (∀ x, Dense g (A.test x)) ∧
      ∀ a x y z, Inside B a → Inside B x → Inside B y → Inside B z →
        Line a x y z → x≠y → A.good a → A.good z → A.tag a=A.tag z →
        ∀ i, I x i=I y i →
          (A.test x i → Line (Y a i) (Y x i) (Y y i) (Y z i) ∧ Y x i≠Y y i) ∧
          (¬A.test x i → Y x i=Y y i)

theorem identity (D B Q : Nat) : Tracked D B D B 1 1 1 1 Q 0 := by
  refine ⟨fun v _ => v,fun _ _ => ⟨0,by decide⟩,fun _ a _ => a,?_⟩
  intro xs _
  refine ⟨⟨fun _ => ⟨0,by decide⟩,fun _ => True,fun _ _ => True⟩,
    by simp [cnt_const],fun _ => all_dense 1 (by decide),?_⟩
  intro a x y z _ _ _ _ line ne _ _ _ _ _
  exact ⟨fun _ => ⟨line,ne⟩,fun no => False.elim (no trivial)⟩

theorem detect_local (ys : List β) (W : β → Cloud m n) (hn : 0<n)
    (hh : 0<H) (hk : 0<k) (dim : n≤k^2) (scales : n*(2*B)^2<2^s)
    (budget : 4*2^t*repeatCount t≤q H) (bound : ∀ x ∈ ys, ∀ i, Inside B (W x i)) :
    ∃ A : Attempt β (primaryCost t H k m s) m,
      2^t*cnt ys (fun x => ¬A.good x)≤s*m*ys.length ∧
      ∀ a x y z, (∀ i, Inside B (W x i)) → (∀ i, Inside B (W y i)) →
        A.good a → A.good z → A.tag a=A.tag z →
        ∀ i, Line (W a i) (W x i) (W y i) (W z i) → (A.test x i ↔ W x i≠W y i) := by
  let i (p : Fin (s*m)) := (unpair p).2
  have get (p : Fin (s*m)) := post (C:=spreadFactor) ys (fun x => W x (i p)) hn hh
    (Nat.two_pow_pos (unpair p).1.val) hk dim budget (fun x hx => bound x hx _)
  let f p := Classical.choose (get p)
  let good p := Classical.choose (Classical.choose_spec (get p))
  let trigger p := Classical.choose (Classical.choose_spec (Classical.choose_spec (get p)))
  have ok (p) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (get p)))
  let S (x : β) (j : Fin m) := ∃ e : Fin s, trigger (join e j) (W x j)
  refine ⟨⟨fun x => word (s*m) (fun p => f p x),fun x => ∀ p, good p x,
    S⟩,?_,?_⟩
  · have h := joint (Q:=2^t) (R:=1) ys good (fun p => by rw [Nat.one_mul]; exact (ok p).1)
    rw [Nat.mul_one] at h
    exact h
  intro a x y z hx hy ha hz eq j line
  have hit (ne : W x j≠W y j) : S x j := by
    let v := dist (W x j) (W y j)
    have pos : 0<v := positive ne
    have cap : v<2^s := Nat.lt_of_le_of_lt (norm_diff (hx j) (hy j)) scales
    let e : Fin s := ⟨v.log2,Nat.lt_of_not_ge (fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) h)
        (Nat.log2_self_le (Nat.ne_of_gt pos))) cap)⟩
    have u : v≤spreadFactor*2^e.val := by
      apply Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (show 2≤spreadFactor by decide)
    refine ⟨e,?_⟩
    have claim := (ok (join e j)).2.2 a x y z
    simp only [i,unpair_join] at claim
    exact claim line (Nat.log2_self_le (Nat.ne_of_gt pos)) u (ha _) (hz _)
      (congrFun (word_inj (s*m) eq) _)
  refine ⟨fun test same => ?_,hit⟩
  obtain ⟨l,h⟩ := test
  have no := (ok (join l j)).2.1 a (ha _)
  simp only [i,unpair_join] at no
  rw [line_equal line same] at no
  exact no h

theorem detect (ys : List β) (W : β → Cloud m n) (hn : 0<n)
    (hh : 0<H) (hk : 0<k) (dim : n≤k^2) (scales : n*(2*B)^2<2^s) (pg : 0<g)
    (budget : 4*2^t*repeatCount t≤q H) (bound : ∀ x ∈ ys, ∀ i, Inside B (W x i)) :
    ∃ A : Attempt β (primaryCost t H k m s) m,
      2^t*cnt ys (fun x => ¬A.good x)≤s*m*ys.length ∧
      (∀ x, Dense g (A.test x)) ∧
      ∀ a x y z, (∀ i, Inside B (W x i)) → (∀ i, Inside B (W y i)) →
        (∀ i, Line (W a i) (W x i) (W y i) (W z i)) →
        Dense g (fun i => W x i≠W y i) → A.good a → A.good z →
        A.tag a=A.tag z → ∀ i, A.test x i ↔ W x i≠W y i := by
  obtain ⟨A,cost,ok⟩ := detect_local ys W hn hh hk dim scales budget bound
  refine ⟨⟨A.tag,A.good,fun x => accept g (A.test x)⟩,cost,fun _ => dense_accept pg _,?_⟩
  intro a x y z hx hy line density ha hz eq j
  have h (i) := ok a x y z hx hy ha hz eq i (line i)
  have hit : Dense g (A.test x) :=
    Nat.le_trans density (Nat.mul_le_mul_left _ (cnt_mono (fun i _ => (h i).mpr)))
  exact ⟨fun u => (h j).mp (u hit),fun n _ => (h j).mpr n⟩

theorem project (hn : 0<n) (hh : 0<H) (hk : 0<k) (dim : n≤k^2)
    (scales : n*(2*((m+1)^r*B))^2<2^s) (pg : 0<g) (room : m+g*r≤g*m)
    (budget : 4*2^t*repeatCount t≤q H) :
    Tracked (n*r) B n ((m+1)^r*B) (primaryCost t H k m s) 1 m g (2^t) (s*m) := by
  refine ⟨spread m n r,fun _ _ => ⟨0,by decide⟩,fun _ v => spread_bounded v,?_⟩
  intro xs bound
  obtain ⟨A,bad,dense,ok⟩ := detect xs (spread m n r) hn hh hk dim scales pg budget
    (fun _ h => spread_bounded (bound _ h))
  refine ⟨A,bad,dense,?_⟩
  intro a x y z _ hx hy _ line ne ha hz eq i _
  have e := ok a x y z (spread_bounded hx) (spread_bounded hy) (spread_line line)
    (spread_dense ne room) ha hz eq i
  exact ⟨fun t => ⟨spread_line line _,e.mp t⟩,fun f => Classical.byContradiction (fun h => f (e.mpr h))⟩

theorem change (e J n B Q : Nat) (top : 2*B<(base e)^J) :
    Tracked n B (n*J) (side e) 1 (markCost (n*J) e) 1 1 Q 0 := by
  let Y (x : Point n) := split e J B x
  let code x := word (n*J) (fun i => label e (Y x i))
  refine ⟨fun x _ => Y x,fun x _ => code x,fun x _ _ => split_bounded e J B x,?_⟩
  intro xs _
  refine ⟨⟨fun _ => ⟨0,by decide⟩,fun _ => True,fun _ _ => True⟩,
    by simp [cnt_const],fun _ => all_dense 1 (by decide),?_⟩
  intro a x y z ha hx hy hz line ne _ _ _ _ same
  have eq := word_inj (n*J) same
  refine ⟨fun _ => ⟨fun i => ⟨?_,?_⟩,fun t => ne (split_inj hx hy top t)⟩,
    fun no => False.elim (no trivial)⟩
  · exact split_mid ha hx hy (fun j => (line j).1) (fun j => congrFun eq j) i
  · rw [Int.add_comm]
    exact split_mid hz hy hx (fun j => (Int.add_comm _ _).trans (line j).2)
      (fun j => (congrFun eq j).symm) i

end
end Batches
end PathWeaverFormal.Alternating
