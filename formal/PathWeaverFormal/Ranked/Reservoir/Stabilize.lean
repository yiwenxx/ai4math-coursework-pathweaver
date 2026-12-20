import PathWeaverFormal.Ranked.Reservoir.Quota

/-!
Choose a nonempty family that is both robust under further prescriptions
and diffuse away from the forced right coordinates.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

variable {F : List α → List α} {P Q w H U : List α} {V : List (List α)}

variable {D : List (List α)} {i j : Nat}

structure Instance (U : List α) (F : List α → List α)
    (D : List (List α)) (s L d z : Nat) : Prop where
  all : ∀ x, x∈U
  nd : U.Nodup
  room : s+z≤U.length
  labels : D.length*2^L≤2^d
  short : ∀ v∈D, v.length≤L
  answers : ∀ X, X.Nodup → X.length=s → F X∈D ∧ separate X (F X)

theorem trim_room (nd : U.Nodup) (P : List α) :
    U.length≤(trim P U).length+P.length := by
  have a := List.Nodup.length_le_of_subset (nodup_pick (· ∈ P) nd)
    (l₂:=P) (fun _ h => (picked.mp h).2)
  rw [length_pick] at a
  rw [trim,length_pick]
  have := cnt_neg U (· ∈ P)
  omega

theorem nonempty (a : Instance U F D s L d z) (p : P.length≤s) (q : Q.length≤z)
    (sep : separate P Q) : 0<(pool D F s P Q).length := by
  have e : s≤(uniq (trim Q U)).length := by
    have u := List.Nodup.length_le_of_subset (nodup_pick (· ∉ Q) a.nd)
      (l₂:=uniq (trim Q U)) (fun _ h => in_uniq.mpr h)
    change (trim Q U).length≤_ at u
    have := trim_room a.nd Q
    have := a.room
    omega
  obtain ⟨X,nd,size,sub,l⟩ := fit P _ p e
  obtain ⟨ans,v⟩ := a.answers X nd size
  apply List.length_pos_of_mem (a:=F X)
  refine pool_in.mpr ⟨ans,X,nd,size,sub,?_,rfl,v⟩
  intro i hi
  rcases List.mem_append.mp (l hi) with h|h
  · exact sep _ h
  exact (trim_in.mp h).2

theorem stabilize_from (a : Instance U F D s L d z) (h : Budget s k L d z)
    (sep : separate P Q) (p : P.length≤j*L) (q : Q.length≤bill s k L i j)
    (pl : P.length≤s) (ql : Q.length≤z)
    (x : Quota (16*k) d i (pool D F s P Q).length)
    (y : Quota 4 d j (pool D F s P Q).length) :
    ∃ P' Q' V', P'.length≤s ∧ Q'.length+k*L≤z ∧ Ready F s k L P' Q' V' := by
  induction m : (pool D F s P Q).length using Nat.strongRecOn generalizing P Q i j with
  | ind m ih =>
    subst m
    have pos := nonempty a pl ql sep
    have pk := h.pk
    obtain ⟨le,cap⟩ := h.cap (x.bound (by omega) pos) (y.bound (by decide) pos)
    obtain ⟨bi,bj,bij⟩ := bill_step s k L i j
    apply Classical.byContradiction
    intro no
    apply no
    refine ⟨P,Q,pool D F s P Q,pl,by omega,pos,?_,?_,?_,?_⟩
    · exact fun v hv => a.short v (pool_in.mp hv).1
    · intro v hv
      obtain ⟨_,X,_,_,sub,_,_,off⟩ := pool_in.mp hv
      exact fun i hi t => off i (sub t) hi
    · intro w H len free space
      apply Nat.le_of_not_gt
      intro failure
      let P' := P++w
      let Q' := Q++trim P' H
      have drop := strong_drop (D:=D) (F:=F) (s:=s) (P':=P') (Q':=Q')
        (P:=P) (Q:=Q) (fun _ e => List.mem_append_left _ e)
        (fun _ e => List.mem_append_left _ e)
      obtain ⟨cut,lt⟩ := large_loss drop failure
      have cp : P'.length≤(j+1)*L := by
        rw [Nat.succ_mul]
        exact Nat.le_trans (Nat.le_of_eq (List.length_append)) (Nat.add_le_add p len)
      have cq : Q'.length≤bill s k L i (j+1) := by
        rw [bj]
        exact Nat.le_trans (Nat.le_of_eq (List.length_append))
          (Nat.add_le_add q (Nat.le_trans (trim_len ..) space))
      have clean : separate P' Q' := by
        intro u hu t
        rcases List.mem_append.mp t with b|b
        · exact (List.mem_append.mp hu).elim (fun r => sep u r b) (fun r => free u r b)
        exact (trim_in.mp b).2 hu
      exact no (ih _ lt clean cp cq (Nat.le_trans cp le) (by omega)
        (x.mono (Nat.le_of_lt lt)) (y.advance cut) rfl)
    · intro X len safe
      apply Nat.le_of_not_gt
      intro failure
      have drop := weak_drop (D:=D) (P:=P) (F:=F) (s:=s) safe
      obtain ⟨cut,lt⟩ := little_loss drop failure
      have cq : (Q++trim P X).length≤bill s k L (i+1) j := by
        rw [bi,List.length_append]
        exact Nat.add_le_add q (Nat.le_trans (trim_len ..) len)
      have clean : separate P (Q++trim P X) := by
        intro u hu t
        exact (List.mem_append.mp t).elim (sep u hu) (fun b => (trim_in.mp b).2 hu)
      exact no (ih _ lt clean p cq pl (by omega) (x.advance cut)
        (y.mono (Nat.le_of_lt lt)) rfl)

theorem stabilize (a : Instance U F D s L d z) (h : Budget s k L d z) :
    ∃ P Q V, P.length≤s ∧ Q.length+k*L≤z ∧ Ready F s k L P Q V := by
  have top := Nat.le_trans (pool_top (P:=[]) (Q:=[]) (F:=F) (s:=s) a.short) a.labels
  exact stabilize_from a h (P:=[]) (Q:=[]) (i:=0) (j:=0) (by simp [separate])
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Quota.start top) (Quota.start top)

theorem right_row (a : Instance U F D s L d z) (h : Budget s k L d z)
    (space : s+16*z*s≤U.length) (test : List (List α))
    (short : ∀ w∈test, w.length≤L) (num : 4*test.length≤2^d) :
    ∃ Z : List α, Z.Nodup ∧ Z.length=z ∧ ∀ w∈test, separate w Z →
      ∃ X : List α, X.Nodup ∧ X.length=s ∧ w⊆X ∧ separate X Z ∧ F X⊆Z := by
  obtain ⟨P,Q,V,lp,lq,ok⟩ := stabilize a h
  have u := trim_room a.nd P
  have v : 16*z≤16*z*s := Nat.le_mul_of_pos_right _ h.ps
  exact reserve ok (U:=trim P U) (nodup_pick _ a.nd) h.pz (by omega)
    (by rw [←Nat.mul_assoc 8 2];change 16*z*s≤_;omega)
    test short num h.time (fun _ e => (trim_in.mp e).2) lq

end
end PathWeaverFormal.Ranked.Reservoir
