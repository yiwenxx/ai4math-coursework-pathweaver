import PathWeaverFormal.Alternating.Checks.Sensor

/-! Combining local checks without multiplying their failure probabilities. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches 

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {f : Fin t → Fin J → Fin (m*2)}
    {K K' U' V' R' w' e i p : Nat} {X : β → Cloud m n}
    {A : Attempt β U m} {M : Rel β} {xs : List β}

def Ensures (J : Nat) (M : Rel β) (A : Attempt β U m)
    (G : β → Fin w → Fin V) (b : β) (p : Fin w) :=
  ∀ a c z, M a b c z → A.good a → A.good z → A.tag a=A.tag z → G b p=G c p →
    Dense (16*J) (A.test b)

def Reports (xs : List β) (M : Rel β) (X : β → Cloud m n) (J U K V w Q R : Nat) : Prop :=
  ∃ (G : β → Fin w → Fin V) (I : β → Fin m → Fin K),
    ∀ ys : List β, ys ⊆ xs →
    ∃ A : Attempt β U m, Q*cnt ys (fun x => ¬A.good x)≤R*ys.length ∧
      Read X I M A ∧ ∀ b, Dense (32*J) (Ensures J M A G b)

def inspect (f : Fin t → Fin J → Fin (m*2)) (G : β → Fin w → Fin V)
    (I : β → Fin m → Fin K) (L : β → Fin (m*2+t) → Fin K') (x : β)
    (i : Fin (w*(m*t))) : Fin (V*reply K K' J) :=
  join (G x (unpair i).1) (ask f (I x) (L x) (unpair i).2)

def merged (A : Attempt β U m) (C : Attempt β U' r) : Attempt β (U*U') r :=
  ⟨fun x => join (A.tag x) (C.tag x),fun x => A.good x ∧ C.good x,C.test⟩

theorem propagate {X : β → Cloud m (n*2)} {C : Attempt β U' (m*2+t)}
    {G : β → Fin w → Fin V} {I : β → Fin m → Fin K} {L : β → Fin (m*2+t) → Fin K'}
    (pj : 0<J) (mt : t≤m*2) (iso : Isolates f)
    (r₀ : Read X I M A) (r₁ : Read (fun x => expand f (X x)) L M C)
    (b : β) (ok : Dense (32*J) (Ensures J M A G b)) :
    Dense (32*J) (Ensures J M (merged A C) (inspect f G I L) b) := by
  by_cases hc : Dense (16*J) (C.test b)
  · exact widen (all_dense _ (by omega : 0<32*J)) (fun _ _ _ _ _ _ _ _ _ _ => hc)
  by_cases ha : Dense (16*J) (A.test b)
  · apply widen (lift_right (offers_drop iso mt pj (A.test b) (C.test b)))
    intro p good a c z l sa sz eq same
    obtain ⟨q,r⟩ := join_inj eq
    obtain ⟨_,u⟩ := join_inj same
    exact False.elim (check (r₀ a b c z l sa.1 sz.1 q) (r₁ a b c z l sa.2 sz.2 r)
      (good ha hc) u)
  · apply widen (lift_left ok)
    intro p good a c z l sa sz eq same
    exact False.elim (ha (good a c z l sa.1 sz.1 (join_inj eq).1 (join_inj same).1))

theorem Reports.step {X : β → Cloud m (n*2)}
    (p : Reports xs M X J U K V w Q R)
    (pj : 0<J) (mt : t≤m*2) (iso : Isolates f)
    (fit : Fits M (fun x => expand f (X x)) B)
    (bounded : ∀ x∈xs, Box B (expand f (X x)))
    (h : Sensor n B (m*2+t) U' K' Q R') :
    Reports xs M (fun x => expand f (X x)) J (U*U') K' (V*reply K K' J) (w*(m*t)) Q (R+R') := by
  obtain ⟨G,I,old⟩ := p
  obtain ⟨L,next⟩ := h _ _ fit
  refine ⟨inspect f G I L,L,?_⟩
  intro ys sub
  obtain ⟨A,cost₀,r₀,e⟩ := old ys sub
  obtain ⟨C,cost₁,r₁⟩ := next ys (fun x hx => bounded x (sub hx))
  refine ⟨merged A C,both _ _ _ cost₀ cost₁,?_,fun b => propagate pj mt iso r₀ r₁ b (e b)⟩
  intro a b c z l sa sz eq
  exact r₁ _ _ _ _ l sa.2 sz.2 (join_inj eq).2

def restricted (xs : List β) (L : Rel β) : Rel β := fun a b c z =>
  a∈xs ∧ b∈xs ∧ c∈xs ∧ z∈xs ∧ L a b c z

theorem start {X : β → Point n} (xs : List β) (pj : 0<J) (pk : 0<K) :
    Reports xs (restricted xs (aligned X)) (fun x (_ : Fin m) => X x) J 1 K 1 1 Q 0 := by
  refine ⟨fun _ _ => ⟨0,by decide⟩,fun _ _ => ⟨0,pk⟩,?_⟩
  intro ys _
  refine ⟨⟨fun _ => ⟨0,by decide⟩,fun _ => True,fun _ _ => True⟩,by simp [cnt_const],?_,?_⟩
  · rintro _ _ _ _ ⟨_,_,_,_,_,ne⟩ _ _ _ _ _
    exact iff_true_intro ne |>.symm
  · intro b
    exact widen (all_dense _ (by omega : 0<32*J))
      (fun _ _ _ _ _ _ _ _ _ _ => all_dense m (by omega))

theorem Reports.close {L : Rel β}
    (p : Reports xs (restricted xs L) X J U K V w Q R)
    (pj : 0<J) (bound : ∀ x∈xs, Box B (X x)) :
    Bundle xs L U (V*(K*(2*B+1)^n)) (w*m) (32*J) Q R := by
  obtain ⟨G,I,ok⟩ := p
  let answer (x : β) (i : Fin (w*m)) :=
    join (G x (unpair i).1) (join (I x (unpair i).2) (encode B (X x (unpair i).2)))
  refine ⟨answer,?_⟩
  intro ys sub
  obtain ⟨A,cost,valid,wide⟩ := ok ys sub
  let test (b : β) (i : Fin (w*m)) := if Dense (16*J) (A.test b) then
      A.test b (unpair i).2 else Ensures J (restricted xs L) A G b (unpair i).1
  refine ⟨⟨A.tag,A.good,test⟩,cost,?_,?_⟩
  · intro b
    by_cases large : Dense (16*J) (A.test b)
    · have l : Dense (32*J) (A.test b) := Nat.le_trans large (Nat.mul_le_mul_right _ (by omega))
      exact widen (lift_right l) (fun _ h => by simpa only [test,large,↓reduceIte] using h)
    · exact widen (lift_left (wide b)) (fun _ h => by simpa only [test,large,↓reduceIte] using h)
  · intro a ha b hb c hc z hz line ga gz eq i hit same
    have l : restricted xs L a b c z := ⟨ha,hb,hc,hz,line⟩
    obtain ⟨q,r⟩ := join_inj same
    obtain ⟨u,v⟩ := join_inj r
    change test b i at hit
    unfold test at hit
    split at hit
    · exact (valid a b c z l ga gz eq _ u).mp hit (decode (bound b hb _) (bound c hc _) v)
    · rename_i no
      exact no (hit _ _ _ l ga gz eq q)

end
end Checks
end PathWeaverFormal.Alternating
