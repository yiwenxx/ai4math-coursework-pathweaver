import PathWeaverFormal.Ranked.Reservoir.Noise

/-!
Only the drop of an entire feasible label is charged. The auxiliary
budget K counts forbidden coordinates, regardless of their source.
-/
namespace PathWeaverFormal.Ranked.Reservoir
open Classical Shell FiniteTables Empirical Sift UniversalSelector
noncomputable section
variable {α β : Type} {n s k l r t d L z K B : Nat}

namespace Pairs

variable {F : List α → List α} {P Q w H U : List α} {V D : List (List α)}

structure Robust (F : List α → List α) (s K L b : Nat) (P Q : List α)
    (V : List (List α)) : Prop where
  pos : 0<V.length
  short : ∀ v∈V, v.length≤L
  free : ∀ v∈V, separate v P
  rich : ∀ w H, w.length≤L → separate w Q → H.length≤K →
    b*cnt V (fun v => ¬deep F s P Q w H v) ≤ V.length

variable {j buffer b : Nat}

theorem reduce_ratio {x y p : Nat} (hi : x+p≤y) (lo : y<b*p) :
    b*x≤(b-1)*y ∧ x<y := by
  have t := Nat.mul_le_mul_left b hi
  rw [Nat.mul_add] at t
  have pn : p≠0 := by intro e;rw [e,Nat.mul_zero] at lo;omega
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem stabilize_from (a : Instance U F D s L d z) (hb : 2≤b) (ls : (b*d+1)*L≤s)
    (rs : (b*d+1)*K+buffer≤z)
    (sep : separate P Q) (p : P.length≤j*L) (q : Q.length≤j*K)
    (pl : P.length≤s) (ql : Q.length≤z)
    (y : Quota b d j (pool D F s P Q).length) :
    ∃ P' Q' V', P'.length≤s ∧ Q'.length+buffer≤z ∧ Robust F s K L b P' Q' V' := by
  induction m : (pool D F s P Q).length using Nat.strongRecOn generalizing P Q j with
  | ind m ih =>
    subst m
    have pos := nonempty a pl ql sep
    have bd := y.bound hb pos
    have le := Nat.le_trans (Nat.mul_le_mul_right L (Nat.succ_le_succ bd)) ls
    have cap := Nat.le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right K (Nat.succ_le_succ bd)) buffer) rs
    change (j+1)*K+buffer≤z at cap
    have bj : (j+1)*K=j*K+K := Nat.succ_mul ..
    apply Classical.byContradiction
    intro no
    apply no
    refine ⟨P,Q,pool D F s P Q,pl,by omega,pos,?_,?_,?_⟩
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
      obtain ⟨cut,lt⟩ := reduce_ratio drop failure
      have cp : P'.length≤(j+1)*L := by
        rw [Nat.succ_mul]
        exact Nat.le_trans (Nat.le_of_eq (List.length_append)) (Nat.add_le_add p len)
      have cq : Q'.length≤(j+1)*K := by
        rw [bj]
        exact Nat.le_trans (Nat.le_of_eq (List.length_append))
          (Nat.add_le_add q (Nat.le_trans (trim_len ..) space))
      have clean : separate P' Q' := by
        intro u hu t
        rcases List.mem_append.mp t with b|b
        · exact (List.mem_append.mp hu).elim (fun r => sep u r b) (fun r => free u r b)
        exact (trim_in.mp b).2 hu
      exact no (ih _ lt clean cp cq (Nat.le_trans cp le) (by omega)
        (y.advance cut) rfl)

theorem stabilize (a : Instance U F D s L d z) (hb : 2≤b) (ls : (b*d+1)*L≤s)
    (rs : (b*d+1)*K+buffer≤z) :
    ∃ P Q V, P.length≤s ∧ Q.length+buffer≤z ∧ Robust F s K L b P Q V := by
  have top := Nat.le_trans (pool_top (P:=[]) (Q:=[]) (F:=F) (s:=s) a.short) a.labels
  exact stabilize_from a hb ls rs (P:=[]) (Q:=[]) (j:=0) (by simp [separate])
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Quota.start top)

def avail (F : List α → List α) (s : Nat) (P Q w Y : List α)
    (A : List (List α)) (v : List α) :=
  deep F s P Q w (A.flatten++Y) v

theorem down {Y : List α} : Down (avail F s P Q w Y) := by
  intro A B v sub u
  refine relax (List.Subset.refl _) ?_ u
  intro x hx
  simp only [List.mem_append,trim_in,List.mem_flatten] at hx ⊢
  grind [List.Subset]

theorem self {Y v : List α} {A : List (List α)} (u : avail F s P Q w Y A v) :
    avail F s P Q w Y (v::A) v := by
  obtain ⟨X,n,e,hp,hq,b,c⟩ := u
  refine ⟨X,n,e,hp,?_,b,c⟩
  intro x hx a
  rcases List.mem_append.mp a with l|l
  · exact hq x hx (List.mem_append_left _ l)
  obtain ⟨q,r⟩ := trim_in.mp l
  rw [List.flatten_cons,List.append_assoc] at q
  rcases List.mem_append.mp q with l|l
  · exact c x hx l
  exact hq x hx (List.mem_append_right _ (trim_in.mpr ⟨l,r⟩))

theorem base_jam (ok : Robust F s (4*d*L) L 4 P Q V) (sw : w.length≤L)
    (fr : separate w Q) :
    2^d*cnt (words V (2*d)) (blocked F s P Q w [] · []) ≤ V.length^(2*d) := by
  have a : Open (avail F s P Q w []) V (2*d+2*d) := by
    intro T sub size
    have b := Nat.le_trans (flatten_bound sub ok.short)
      (Nat.mul_le_mul_right L (show T.length≤4*d by omega))
    have c := ok.rich w (T.flatten++[]) sw fr (by simpa using b)
    have v := cnt_neg V (deep F s P Q w (T.flatten++[]))
    have t := cnt_mono (xs:=V) (P:=deep F s P Q w (T.flatten++[]))
      (Q:=fun x => avail F s P Q w [] (x::T) x) (fun _ _ z => self z)
    omega
  have z := jam_bound (E:=avail F s P Q w []) down a ok.pos
  rw [show Jam (avail F s P Q w []) [] = (fun A => blocked F s P Q w [] A []) from
    funext fun A => by simp [Jam,avail,blocked]] at z
  exact z

end Pairs
end
end PathWeaverFormal.Ranked.Reservoir
