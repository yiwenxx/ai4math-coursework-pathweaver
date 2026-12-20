import PathWeaverFormal.Roth.Harmonics.Block

/-! Charge a whole packet to the Riesz product while buying one frequency. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n m p q a b d t j : Nat} [NeZero n] {r : Primitive n} {x k : G n} {s : Real}

variable {xs ys : List (G n)} {V Z W : Part n} {u H c : Nat}

structure Packet (r : Primitive n) (V Z : Part n) (u : Nat)
    (xs ys : List (G n)) : Prop where
  len : xs.length=ys.length*depth u
  src : ∀ k ∈ xs, ∃ i ∈ ys, ∃ a, a<depth u ∧ k=(↑(2^a:Nat):G n)*i
  ind : r.Independent V xs
  high : ∀ i ∈ ys, tall r Z u i

theorem greedy (r : Primitive n) (V Z : Part n) (u c : Nat) :
    ∃ xs ys, Packet r V Z u xs ys ∧ ys.length≤c ∧
      (ys.length=c ∨ ∀ k, tall r Z u k → ¬r.Independent V (insert k xs (depth u))) := by
  induction c with
  | zero =>
    exact ⟨[],[],⟨by simp,by simp,by rw [Independent];trivial,by simp⟩,Nat.le_refl _,Or.inl rfl⟩
  | succ c ih =>
    obtain ⟨xs,ys,P,len,h⟩ := ih
    rcases h with e|stop
    · by_cases a : ∃ k, tall r Z u k ∧ r.Independent V (insert k xs (depth u))
      · obtain ⟨k,fixed,ind⟩ := a
        refine ⟨_,k::ys,⟨?_,?_,ind,?_⟩,by simp [e],Or.inl (by simp [e])⟩
        · rw [insert_length,P.len,List.length_cons,Nat.succ_mul]
        · intro z hz
          rcases in_block hz with m|⟨i,l,g⟩
          · obtain ⟨w,hw,rest⟩ := P.src z m
            exact ⟨w,List.mem_cons_of_mem _ hw,rest⟩
          exact ⟨k,by simp,i,l,g⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|m
          · exact fixed
          exact P.high z m
      exact ⟨xs,ys,P,by omega,Or.inr (fun k z v => a ⟨k,z,v⟩)⟩
    exact ⟨xs,ys,P,by omega,Or.inr stop⟩

theorem stop (r : Primitive n) (V : Part n) (loss : Loss W Z (H+1))
    (buf : ∀ t, reach V (limit H 2) t → ∀ x ∈ Z, x-t ∈ W)
    (cost : c*depth u=limit H 2) :
    ∃ xs ys, Packet r V Z u xs ys ∧ ys.length<c ∧
      ∀ k, tall r Z u k → ∃ i : Nat, 0<i ∧ i<2^depth u ∧ ¬r.Away V xs ((↑i:G n)*k) := by
  obtain ⟨xs,ys,P,len,h⟩ := greedy r V Z u c
  have no : ys.length≠c := by
    intro eq
    have l : xs.length=limit H 2 := by rw [P.len,eq,cost]
    have spec (k) (hk : k ∈ xs) : r.Spec Z (↑(2:Nat)) k := by
      obtain ⟨i,m,a,p,rfl⟩ := P.src k hk
      exact multiples (P.high i m) p
    have low := r.riesz_lower (by decide : 0<2) l spec
    have high := r.riesz_upper P.ind (S:=Z) (W:=W) (by rw [l];exact buf)
    have big := le_trans (R.mulL low Z.s0) high
    have b := loss.cast
    have e := R.strictR (dy.strict (show H+1+1<H+3 by omega)) Z.sp
    rw [dy.add (H+1) 1,dy.one] at e
    grind only
  refine ⟨xs,ys,P,by omega,?_⟩
  intro k v
  apply Classical.byContradiction
  intro fail
  exact (h.resolve_left no) _ v (add_block P.ind fun i pi li =>
    Classical.byContradiction (fun ne => fail ⟨i,pi,li,ne⟩))

theorem far_from_span {w : Real} (p : 0≤s) (good : ∀ i ∈ xs, r.gap i x≤s)
    (aux : ∀ k, r.Spec V 2 k → r.gap k x≤w)
    (out : w+(xs.length:Real)*s<r.gap k x) : r.Away V xs k := by
  induction xs generalizing k with
  | nil =>
    rw [Away]
    intro h
    rw [List.length_nil,Semiring.natCast_zero] at out
    have := aux _ h
    grind only
  | cons i xs ih =>
    rw [List.length_cons,Semiring.natCast_succ] at out
    have l := good _ (List.mem_cons_self ..)
    have th := fun j hj => good j (List.mem_cons_of_mem i hj)
    rw [Away]
    refine ⟨ih th (by grind only),ih th ?_,ih th ?_⟩
    · have e := r.gap_sub x (k+i) i
      rw [show k+i-i=k by grind only,r.gap_symm x k,r.gap_symm x (k+i),r.gap_symm x i] at e
      grind only
    · have e := r.gap_add x (k-i) i
      rw [show k-i+i=k by grind only,r.gap_symm x k,r.gap_symm x (k-i),r.gap_symm x i] at e
      grind only

end
end PathWeaverFormal.Roth.Restart.Harmonics
