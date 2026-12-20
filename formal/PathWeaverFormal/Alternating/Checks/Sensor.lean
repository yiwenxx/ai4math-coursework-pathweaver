import PathWeaverFormal.Alternating.Checks.Blocks

/-! Local shell tests on independently re-expanded integer blocks. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches 

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {f : Fin t → Fin J → Fin (m*2)}
    {K K' U' V' R' w' e i p : Nat} {X : β → Cloud m n}
    {A : Attempt β U m} {M : Rel β} {xs : List β}

def Box (B : Nat) (Z : Cloud m n) := ∀ i, Inside B (Z i)

def Fits (M : Rel β) (X : β → Cloud m n) (B : Nat) :=
  ∀ a b c z, M a b c z → Box B (X a) ∧ Box B (X b) ∧ Box B (X c) ∧ Box B (X z) ∧
    ∀ i, Line (X a i) (X b i) (X c i) (X z i)

def Read (X : β → Cloud m n) (I : β → Fin m → Fin K) (M : Rel β) (A : Attempt β U m) :=
  ∀ a b c z, M a b c z → A.good a → A.good z → A.tag a=A.tag z →
    ∀ i, I b i=I c i → (A.test b i ↔ X b i≠X c i)

def Sensor (n B m U K Q R : Nat) : Prop :=
  ∀ ⦃β : Type⦄ (X : β → Cloud m n) (M : Rel β), Fits M X B →
  ∃ I : β → Fin m → Fin K, ∀ ys : List β, (∀ x∈ys, Box B (X x)) →
    ∃ A : Attempt β U m, Q*cnt ys (fun x => ¬A.good x)≤R*ys.length ∧ Read X I M A

theorem sensor (top : 2*B<(base e)^r) (hn : 0<n*r)
    (hh : 0<H) (hk : 0<k) (dim : n*r≤k^2) (scales : n*r*(2*side e)^2<2^s)
    (budget : 4*2^t*repeatCount t≤q H) :
    Sensor n B m (primaryCost t H k m s) (markCost (n*r) e) (2^t) (s*m) := by
  intro β X M fit
  let W (x : β) i := split e r B (X x i)
  let I (x : β) i := word (n*r) (fun j => label e (W x i j))
  refine ⟨I,?_⟩
  intro ys _
  have bound (x : β) (i) : Inside (side e) (W x i) := split_bounded _ _ _ _
  obtain ⟨A,cost,h⟩ := detect_local ys W hn hh hk dim scales budget (fun x _ => bound x)
  refine ⟨A,cost,?_⟩
  intro a b c z l ha hz eq i same
  obtain ⟨sa,sb,sc,sz,line⟩ := fit _ _ _ _ l
  have tags := word_inj (n*r) same
  have good : Line (W a i) (W b i) (W c i) (W z i) := by
    intro j
    refine ⟨split_mid (sa _) (sb _) (sc _) (fun k => (line i k).1)
      (fun k => congrFun tags k) j,?_⟩
    rw [Int.add_comm]
    exact split_mid (sz _) (sc _) (sb _) (fun k => (Int.add_comm _ _).trans (line i k).2)
      (fun k => (congrFun tags k).symm) j
  have g := h a b c z (bound _) (bound _) ha hz eq _ good
  exact ⟨fun mark u => (g.mp mark) (congrArg (split e r B) u),fun ne => g.mpr
    (fun v => ne (split_inj (sb _) (sc _) top v))⟩

theorem Sensor.relax {B' : Nat} (p : Sensor n B m U K Q R) (bb : B'≤B)
    (uu : U≤U') (kk : K≤K') (rr : R≤R') : Sensor n B' m U' K' Q R' := by
  intro β X M fit
  have grow (x) (b : Box B' (X x)) : Box B (X x) := fun i j => Nat.le_trans (b i j) bb
  obtain ⟨I,h⟩ := p X M (by
    intro a b c z l
    obtain ⟨h₀,h₁,h₂,h₃,ok⟩ := fit _ _ _ _ l
    exact ⟨grow _ h₀,grow _ h₁,grow _ h₂,grow _ h₃,ok⟩)
  refine ⟨fun x i => (I x i).castLE kk,?_⟩
  intro ys bound
  obtain ⟨A,cost,valid⟩ := h ys (fun x hx => grow _ (bound x hx))
  refine ⟨⟨fun x => (A.tag x).castLE uu,A.good,A.test⟩,
    Nat.le_trans cost (Nat.mul_le_mul_right _ rr),?_⟩
  intro a b c z l ha hz eq i same
  exact valid a b c z l ha hz (Fin.ext (congrArg (@Fin.val U') eq)) i
    (Fin.ext (congrArg (@Fin.val K') same))

end
end Checks
end PathWeaverFormal.Alternating
