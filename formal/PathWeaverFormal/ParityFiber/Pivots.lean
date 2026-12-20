import PathWeaverFormal.ParityFiber.Binary

/-!
Elimination by columns. A second pivot list on the complement
gives two parity relations meeting in exactly one row.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

def Spans (xs : List α) (cs : List β) (f : α → β → Bool) (L : List α) :=
  ∀ x∈xs, ∃ ws : List α, ws ⊆ L ∧ ∀ c∈cs, parity ws (fun u => f u c)=f x c

theorem pivots (xs : List α) (cs : List β) (f : α → β → Bool) :
    ∃ L : List α, L ⊆ xs ∧ L.length≤cs.length ∧ Spans xs cs f L := by
  induction cs generalizing f with
  | nil => exact ⟨[],by simp,by simp,fun _ _ => ⟨[],by simp,by simp⟩⟩
  | cons c cs ih =>
    by_cases ok : ∃ y∈xs, f y c=true
    · obtain ⟨y,hy,one⟩ := ok
      let g (x : α) (b : β) := f x b ^^ (f x c && f y b)
      obtain ⟨L,sub,len,h⟩ := ih g
      refine ⟨y::L,List.cons_subset.mpr ⟨hy,sub⟩,by simp [len],?_⟩
      intro x hx
      obtain ⟨ws,mem,rep⟩ := h x hx
      let flag := parity ws (fun u => f u c) ^^ f x c
      let vs := if flag then y::ws else ws
      have par (b : β) : parity vs (fun u => f u b) =
          ((flag && f y b) ^^ parity ws (fun u => f u b)) := by
        unfold vs;cases flag <;> simp [par_cons]
      have left : ws ⊆ y::L := fun _ hu => List.mem_cons_of_mem _ (mem hu)
      refine ⟨vs,?_,?_⟩
      · unfold vs;split
        · exact List.cons_subset.mpr ⟨List.mem_cons_self,left⟩
        · exact left
      intro b hb
      rw [par]
      rcases List.mem_cons.mp hb with rfl|hb
      · rw [one];unfold flag
        generalize parity ws _ = a
        cases a <;> cases f x b <;> rfl
      · have e := rep b hb
        unfold g at e
        rw [par_add,par_mul'] at e
        have cancel (a b c d e : Bool) : (a ^^ (b && e))=(c ^^ (d && e)) →
            (((b ^^ d) && e) ^^ a)=c := by revert a b c d e;decide
        exact cancel _ _ _ _ _ e
    · obtain ⟨L,sub,len,h⟩ := ih f
      refine ⟨L,sub,by simp;omega,?_⟩
      intro x hx
      obtain ⟨ws,mem,rep⟩ := h x hx
      refine ⟨ws,mem,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · have zero (u : α) (hu : u∈xs) : f u b=false :=
          Bool.eq_false_iff.mpr (fun t => ok ⟨u,hu,t⟩)
        exact (par_false (fun u h => zero u (sub (mem h)))).trans (zero x hx).symm
      · exact rep _ hb

structure Relations (xs : List α) (cs : List β) (f : α → β → Bool) where
  x : α
  S : List α
  T : List α
  left : x::S ⊆ xs
  right : x::T ⊆ xs
  apart : ∀ u∈S, u∉x::T
  skip : x∉T
  lowS : ∀ c∈cs, parity (x::S) (fun u => f u c)=false
  lowT : ∀ c∈cs, parity (x::T) (fun u => f u c)=false

theorem relations (xs : List α) (cs : List β) (f : α → β → Bool)
    (nd : xs.Nodup) (big : 2*cs.length<xs.length) : Nonempty (Relations xs cs f) := by
  obtain ⟨L,hL,lL,spL⟩ := pivots xs cs f
  let rest := pick xs (fun x => x∉L)
  obtain ⟨M,hM,lM,spM⟩ := pivots rest cs f
  have witness : ∃ x∈xs, x∉L++M := by
    apply Classical.byContradiction
    intro no
    have h := nd.length_le_of_subset (l₂:=L++M)
      (fun {x} hx => Classical.byContradiction (fun bad => no ⟨x,hx,bad⟩))
    rw [List.length_append] at h
    omega
  obtain ⟨x,hx,miss⟩ := witness
  obtain ⟨S,sS,lowS⟩ := spL _ hx
  obtain ⟨T,sT,lowT⟩ := spM _ (picked.mpr ⟨hx,fun b => miss (List.mem_append_left _ b)⟩)
  refine ⟨⟨x,S,T,List.cons_subset.mpr ⟨hx,fun _ h => hL (sS h)⟩,
    List.cons_subset.mpr ⟨hx,fun _ h => (picked.mp (hM (sT h))).1⟩,?_,
    fun h => miss (List.mem_append_right _ (sT h)),?_,?_⟩⟩
  · intro u hu ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact miss (List.mem_append_left _ (sS hu))
    exact (picked.mp (hM (sT ht))).2 (sS hu)
  · intro c hc;rw [par_cons,lowS c hc,Bool.xor_self]
  · intro c hc;rw [par_cons,lowT c hc,Bool.xor_self]

theorem diagonal (xs : List α) (cs : List β) (f g : α → β → Bool) (nd : xs.Nodup)
    (dot : ∀ x∈xs, ∀ y∈xs, parity cs (fun b => f x b && g y b)=decide (x=y)) :
    xs.length≤cs.length := by
  obtain ⟨L,hL,lL,spL⟩ := pivots xs cs f
  suffices xs ⊆ L from Nat.le_trans (nd.length_le_of_subset this) lL
  intro x hx
  obtain ⟨ws,mem,rep⟩ := spL x hx
  apply Classical.byContradiction
  intro miss
  have h : parity ws (fun u => parity cs (fun b => f u b && g x b))=false := by
    apply par_false
    intro u hu
    rw [dot u (hL (mem hu)) x hx,decide_eq_false (by intro e;subst u;exact miss (mem hu))]
  rw [par_swap] at h
  have eq : parity cs (fun b => parity ws (fun u => f u b && g x b))=
      parity cs (fun b => f x b && g x b) :=
    par_congr (by intro b hb;rw [par_mul',rep b hb])
  rw [eq,dot x hx x hx,decide_eq_true rfl] at h
  contradiction

end
end PathWeaverFormal.ParityFiber
