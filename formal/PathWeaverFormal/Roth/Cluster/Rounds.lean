import PathWeaverFormal.Roth.Cluster.Resolution

/-! A weaker peak would increase the penalized score inside a flat interval. -/
namespace PathWeaverFormal.Roth.Restart.Cluster
open Lean.Grind Std Classical FiniteTables
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

variable {n b j e z : Nat} {S : Source n} {A B X : Part n}
  {r : Primitive n} {Γ : List (G n)}

theorem peak (S : Source n) (large : (133/128:Real)≤energy S B X) :
    ∃ t, Reward 1 (B.size*S.mu t) := by
  apply Classical.byContradiction
  intro no
  have cap (x) : B.size*S.mu x≤33/32 := by
    have h : ¬33/32≤B.size*S.mu x := fun t => no ⟨_,Reward.low t⟩
    grind only
  have hit (t) : F S B t ≤ 33/32 := by
    unfold F corr
    rw [← sm.mul]
    calc
      _ ≤ whole (fun i => S.mu i*(33/32)) := sm.le (fun i _ => by
        rw [CommRing.mul_comm B.size,Semiring.mul_assoc,CommRing.mul_comm _ B.size]
        exact R.mulL (cap _) (S.mu0 _))
      _ = _ := by rw [whole,sm.right,show sm (space n) S.mu=1 from S.sum,Semiring.one_mul]
  have u : energy S B X≤33/32 := Part.avg_hi (fun _ _ => Part.avg_hi (fun _ _ => hit _))
  grind only

theorem last_gain {M w : Real} {l : Nat} (p : 17/16≤M) (t : (1-17*eps l)*M≤w) :
    133/128≤w := by
  have := small l
  have h := R.mulL p (by grind only : 0≤1-17*eps l)
  grind only

variable [NeZero n] (W : r.Reg Γ (4*b) e) (T : r.Reg Γ (4*b) (e+3*step (4*b)))

include T in
theorem rounds (hb : 8≤b) (len : Γ.length≤base b^20)
    (price : Price (.start A) B (ht b))
    (seed : ∃ X, X ⊆ W.B ∧ Loss W.B X (first b) ∧ 9/8≤energy (.start A) B X) :
    CaptureAt r A B b Γ.length (e+8*step (4*b)) (rate b) := by
  obtain ⟨i,f,uw,plus,diff⟩ := Joint.spatial W T A B hb
  obtain ⟨I,s,t,v⟩ := seed
  obtain ⟨l,D,d,x,y,hl,hd,eq,baseScore,stage⟩ := Joint.choose_stage hb
    ⟨I,Part.trans s (W.base _),t,v⟩ price f
  let score := Joint.score r A B W.B (W.chain i) b l
  have pos : 0<score d := by
    have : 0<Joint.floor l := Nat.two_pow_pos _
    change 7*Joint.floor l≤8*score d at baseScore
    omega
  obtain ⟨j,S,X,hj,p,dom,sx,lx,record⟩ := Joint.realize pos
  obtain ⟨u,win⟩ := resize stage hj
  have high := Joint.energy_floor (cross_nonneg _ _ _ _) baseScore (le_trans
    (dy.mono (Nat.le_add_right _ (Joint.fine*j))) record)
  have bound (z) (hz : z≤D) (H : Part n) (sub : H ⊆ W.chain (i+1)) (loss : Loss W.B H z) :
      energy S B H^orderK l<dy (score z+Joint.fine*j+1) := by
    have h := Joint.cap hj p dom sub loss l
    rw [eq z (Nat.le_trans hz hd)] at h
    exact h
  obtain ⟨pv,few,many,hv,nz,en⟩ := count b j win.high
  obtain ⟨Z,sub,lz,out⟩ := send p bound uw (W.next _) win pv (room win.wide win.high)
    (Nat.two_pow_pos _) few many hv nz en sx lx record high dom plus diff
  have temp := Nat.le_trans (Nat.mul_le_mul_right (bonus j) (modest hb)) (temporary ⟨hb,hj⟩)
  have cost : Loss T.B Z (payment b j) :=
    lz.more (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hd)) _)
  obtain ⟨Λ,L,rank,still⟩ := extendWithin ⟨hb,hl⟩ T len (Part.trans sub T.bi)
    cost (by decide : 0<2) (bill b j) temp (by omega : e+3*step (4*b)+5*step (4*b)≤e+8*step (4*b))
  by_cases big : ∃ t, dy (bonus j)≤B.size*smooth A L.B t
  · obtain ⟨t,g⟩ := big
    exact ⟨bonus j,Λ,L,t,ht_pos _,rank,reward (ht_pos _) g⟩
  have le (t) : B.size*smooth A L.B t≤dy (bonus j) := by
    have h : ¬dy (bonus j)≤B.size*smooth A L.B t := fun g => big ⟨_,g⟩
    grind only
  obtain ⟨P,change,hp⟩ := Source.restart le
  obtain ⟨J,sJ,lJ,hJ⟩ := out _ P still change
  by_cases stop : j=0
  · subst j
    obtain ⟨t,boost⟩ := peak P (last_gain high hJ)
    rw [change] at boost
    exact ⟨1,Λ,L,t,by decide,rank,boost⟩
  · have inc : score d+1≤score x := Joint.submit
      ⟨j-1,P,J,by omega,hp,decreases r change B,sJ,lJ,
       Joint.overtake (by omega) (cross_nonneg _ _ _ _) record hJ⟩
    have stable : score x=score d := win.stable
    omega

end
end PathWeaverFormal.Roth.Restart.Cluster
