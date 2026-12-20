import PathWeaverFormal.Roth.Harmonics.Charge

/-! Convert the doubled precision into a density increment or an impossible improvement in the score. -/
namespace PathWeaverFormal.Roth.Restart.Harmonics
open Lean.Grind Std Classical FiniteTables Cluster Refine Primitive 
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {n b j e z : Nat} {S : Source n} {A B X : Part n}
  {r : Primitive n} {Γ : List (G n)}

variable [NeZero n] (W : r.Reg Γ (4*b) e) (T : r.Reg Γ (4*b) (e+3*step (4*b)))

include T in
theorem rounds (hb : 8≤b) (len : Γ.length≤base b^20)
    (price : Price (.start A) B (ht b))
    (seed : ∃ X, X ⊆ W.B ∧ Loss W.B X (first b) ∧ 9/8≤energy (.start A) B X) :
    CaptureAt r A B b Γ.length (e+8*step (4*b)) (cost b) := by
  obtain ⟨i,f,uw,plus,diff⟩ := Score.spatial W T A B hb
  obtain ⟨I,s,t,v⟩ := seed
  obtain ⟨l,D,d,y,hl,pl,hd,eq,hy,st⟩ := stage hb
    ⟨I,Part.trans s (W.base _),t,v⟩ price f
  have baseScore := st.height
  let score := Score.score r A B W.B (W.chain i) b l
  have pos : 0<score d := by
    have : 0<Joint.floor (2*l) := Nat.two_pow_pos _
    change 7*Joint.floor (2*l)≤8*score d at baseScore
    omega
  obtain ⟨j,S,X,hj,p,dom,sx,lx,record⟩ := Score.realize pos
  obtain ⟨u,hu,win⟩ := resize st hy hj
  let x := d+spaceFor (2*l) j*u
  have up (i k : Nat) (h : i≤k) : score i≤score k := Score.inc (Part.self _) h
  have high := Joint.energy_floor (cross_nonneg _ _ _ _) baseScore (le_trans
    (dy.mono (Nat.le_add_right _ (Joint.floor l*j))) record)
  have bound (z) (hz : z≤D) (H : Part n) (sub : H ⊆ W.chain (i+1)) (loss : Loss W.B H z) :
      energy S B H^orderK (2*l)<dy (score z+Joint.floor l*j+1) := by
    have h := Score.cap hj p dom sub loss l
    rw [eq z (Nat.le_trans hz hd)] at h
    exact h
  obtain ⟨Z,Y,t,sub,lz,sy,ly,ey,mean⟩ := send_shift p bound uw (W.next _) win up
    (pay b j l) (sample_room pl hj hu) hu hd sx lx record high plus diff
  have temp := Nat.le_trans (Nat.mul_le_mul_right (bonus j) (modest hb)) (temporary ⟨hb,hj⟩)
  obtain ⟨Λ,L,rank,still⟩ := Harmonics.extend hb hl T len sub lz
    (number b j l) (limit_ok hb hj hl) (affordable b j) temp
    (by omega : e+3*step (4*b)+5*step (4*b)≤e+8*step (4*b))
  by_cases big : ∃ t, dy (bonus j)≤B.size*smooth A L.B t
  · obtain ⟨t,g⟩ := big
    exact ⟨bonus j,Λ,L,t,ht_pos _,rank,reward (ht_pos _) g⟩
  have le (t) : B.size*smooth A L.B t≤dy (bonus j) := by
    have h : ¬dy (bonus j)≤B.size*smooth A L.B t := fun g => big ⟨_,g⟩
    grind only
  obtain ⟨P,change,hp⟩ := Source.restart le
  have nn : 0≤energy S B X := cross_nonneg _ _ _ _
  have ex : energy S B X≤(1+eps (2*l))*energy S B X := by
    have := R.mul0 (le_of_lt (ep (2*l))) nn;grind only
  have saved : ∃ J, J ⊆ W.chain i ∧ Loss W.B J x ∧
      (1-18*eps l)*energy S B X≤energy P B J := by
    rcases Harmonics.transmit still dom change nn ey ex mean with g|g
    · exact ⟨Y,sy,ly,g⟩
    · exact ⟨X,sx,lx.more (by unfold x;omega),g⟩
  obtain ⟨J,sJ,lJ,hJ⟩ := saved
  by_cases stop : j=0
  · subst j
    obtain ⟨t,boost⟩ := peak P (final_gain high hJ)
    rw [change] at boost
    exact ⟨1,Λ,L,t,by decide,rank,boost⟩
  · have inc : score d+1≤score x := Score.submit
      ⟨j-1,P,J,by omega,hp,decreases r change B,sJ,lJ,
       Score.overtake (by omega) (cross_nonneg _ _ _ _) record hJ⟩
    have stable : score x=score d := win.stable (Nat.two_pow_pos _) up
    omega

end
end PathWeaverFormal.Roth.Restart.Harmonics
