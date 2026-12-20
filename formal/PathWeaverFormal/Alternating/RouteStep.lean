import PathWeaverFormal.Alternating.Paths

/-! A single collection of complete paths replaces all nested query lists. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Spread

namespace Routes
variable {α β : Type} {m n d s g u U V w Q R t k B H D : Nat}

def primaryCost (t H k m s : Nat) := (slots t H k spreadFactor)^(s*m)

theorem suite (ys : List β) (W : β → Cloud m n) (hn : 0<n)
    (hh : 0<H) (hk : 0<k) (dim : n≤k^2)
    (budget : 4*2^t*repeatCount t≤q H) (bound : ∀ x ∈ ys, ∀ i, Inside B (W x i)) :
    ∃ A : Attempt β (primaryCost t H k m s) m,
      2^t*cnt ys (fun x => ¬A.good x)≤s*m*ys.length ∧
      (∀ b, Dense concentration (A.test b)) ∧
      ∀ a b c z, (∃ e : Fin s, signal W e a b c z) → A.good a → A.good z →
        A.tag a=A.tag z → ∀ i, A.test b i → aligned (fun x => W x i) a b c z := by
  let i (p : Fin (s*m)) := (unpair p).2
  have get (p : Fin (s*m)) := post (C:=spreadFactor) ys (fun x => W x (i p)) hn hh
    (weight_pos (unpair p).1.val) hk dim budget (fun x hx => bound x hx _)
  let f p := Classical.choose (get p)
  let good p := Classical.choose (Classical.choose_spec (get p))
  let trigger p := Classical.choose (Classical.choose_spec (Classical.choose_spec (get p)))
  have ok (p) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (get p)))
  let S (x : β) (j : Fin m) := ∃ e : Fin s, trigger (join e j) (W x j)
  refine ⟨⟨fun x => word (s*m) (fun p => f p x),fun x => ∀ p, good p x,
    fun x => accept concentration (S x)⟩,?_,fun _ => dense_accept (by decide) _,?_⟩
  · have h := joint (Q:=2^t) (R:=1) ys good (fun p => by rw [Nat.one_mul]; exact (ok p).1)
    rw [Nat.mul_one] at h
    exact h
  rintro a b c z ⟨e,line,moderate⟩ ha hz eq
  have hits : Dense concentration (S b) := by
    apply Nat.le_trans moderate
    apply Nat.mul_le_mul_left
    apply cnt_mono
    intro j _ moderate'
    refine ⟨e,?_⟩
    have claim := (ok (join e j)).2.2 a b c z
    simp only [i,unpair_join] at claim
    exact claim (line j) moderate'.1 moderate'.2 (ha _) (hz _) (congrFun (word_inj (s*m) eq) _)
  intro j test
  refine ⟨line j,?_⟩
  intro same
  obtain ⟨l,h⟩ := test hits
  have no := (ok (join l j)).2.1 a (ha _)
  simp only [i,unpair_join] at no
  rw [line_equal (line j) same] at no
  exact no h

theorem descend (h : Step D B d m n s u) (hh : 0<H) (hk : 0<k)
    (dim : n≤k^2) (budget : 4*2^t*repeatCount t≤q H)
    (child : Offers n (D*B) d U V w g (2^t) R) :
    Offers D B d (primaryCost t H k m s*U^m) V (m*w) (concentration*g) (2^t) (s*m+m*R) := by
  intro β xs X cap hx
  obtain ⟨W,bound,active⟩ := project_all xs X h.pos h.dim h.len h.scales hx
  have sub (i : Fin m) := child xs (fun x => W x i) cap (fun x h => bound x h i)
  let G i := Classical.choose (sub i)
  refine ⟨fun x p => G (unpair p).1 x (unpair p).2,?_⟩
  intro ys hy
  obtain ⟨A,bad,dense,force⟩ := suite (s:=s) ys W (Nat.lt_of_lt_of_le (by decide) h.dim)
    hh hk dim budget (fun x h => bound x (hy h))
  have choose (i) := Classical.choose_spec (sub i) ys hy
  let a i := Classical.choose (choose i)
  have ok (i) := Classical.choose_spec (choose i)
  let test (x : β) (p : Fin (m*w)) := A.test x (unpair p).1 ∧
    (a (unpair p).1).test x (unpair p).2
  refine ⟨⟨fun x => join (A.tag x) (word m (fun i => (a i).tag x)),
    fun x => A.good x ∧ ∀ i, (a i).good x,test⟩,
    both _ _ _ bad (joint _ (fun i => (a i).good) (fun i => (ok i).1)),?_,?_⟩
  · exact fun b => whole _ _ (dense b) (fun i => (ok i).2.1 b)
  intro x hx' b hb c hc z hz line px pz eq p hit
  obtain ⟨l,r⟩ := join_inj eq
  have diff := force x b c z (active _ hx' _ hb _ hc _ hz line) px.1 pz.1 l _ hit.1
  exact (ok (unpair p).1).2.2 _ hx' _ hb _ hc _ hz diff (px.2 _) (pz.2 _)
    (congrFun (word_inj m r) _) _ hit.2

end Routes
end PathWeaverFormal.Alternating

