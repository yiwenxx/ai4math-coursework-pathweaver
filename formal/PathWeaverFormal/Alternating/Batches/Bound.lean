import PathWeaverFormal.Alternating.Batches.Run

/-! Accounting between batches. One factor in the number of probes per
batch replaces a factor at each layer. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Cascade

namespace Batches
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {i j a l T : Nat}

def outerCharge (k T i l : Nat) := 6*k+6*i+202*T+2*l
def innerCharge (k T l : Nat) := 12*k+30*T+3*l
def lossCharge (T i l : Nat) := 6*i+30*T+2*l
def trialsPerBatch (T : Nat) := (6*T+1)*8
def Bound (k T i l : Nat) :=
  ∃ w, 0<w ∧ Cost w (20*T+l) ∧
    Output (dim k) (radius T i) (alphabet (outerCharge k T i l))
      (alphabet (innerCharge k T l)) w ((trialsPerBatch T)^l)
      (2^precision k) (2^lossCharge T i l)

theorem name (i : Nat) : Cost (alphabet i) i := Nat.le_refl _

namespace Plan
variable (p : Plan k t T)
include p

theorem first (l : Nat) : Bound k T 0 l := by
  have two : Cost 2 0 := Nat.le_refl _
  have b : Cost (radius T 0) (12*T+1) := by
    apply narrow
    rw [bits,Nat.mul_zero,Nat.pow_zero,Nat.pow_succ]
    have := Nat.two_pow_pos (12*T)
    omega
  have c := (two.mul b).succ.pow (Nat.le_refl (2^(12*k)))
  have g : 0<trialsPerBatch T := Nat.mul_pos (Nat.succ_pos _) (by decide)
  exact ⟨1,by decide,Nat.two_pow_pos _,(at_leaf _ _ _).relax (Nat.two_pow_pos _)
    (c.up (by unfold innerCharge;have := p.pt;omega)).le (Nat.zero_le _) (Nat.pow_pos g)⟩

theorem questions (cap : i+j*T≤2*k) (len : j≤t) (old : Cost w (20*T+l)) :
    Cost (packSize (arity t T^j) (6*T)*w) (20*T+(l+1)) := by
  have a := (narrow (short_nat p.pk (show 6*(j*T)+1≤128*k by have := p.large;omega))).lower
    (p.few len)
  have b := tiny (short_nat p.pk (show 6*T+1≤128*k by have := p.cap;have := p.large;omega))
  have c := b.mul (a.pow (Nat.le_refl (2^(6*T))))
  exact (c.mul old).up (by have := p.pt;have := p.low;omega)

theorem send (l : Nat) :
    Cost (combine (6*T) (alphabet (12*k+21*T)) (alphabet (innerCharge k T l)))
      (innerCharge k T (l+1)) := by
  have a := (name (12*k+21*T)).pow (Nat.le_refl (2^(6*T)))
  have b := ((tiny (Nat.le_refl (2^(6*T)))).mul (name (innerCharge k T l))).succ
  exact (a.mul b).up (by unfold innerCharge;have := p.pt;omega)

theorem attach (cap : i+j*T≤2*k) (len : j≤t) (old : Bound k T i l) :
    Bound k T (i+j*T) (l+1) := by
  obtain ⟨w,pw,cw,prev⟩ := old
  have pos : 0<arity t T := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) Plan.lower
  have q := (p.batch cap len).link prev (Nat.pow_pos pos) (Nat.two_pow_pos _)
  have a : 0<packSize (arity t T^j) (6*T) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.pow_pos pos))
  refine ⟨_,Nat.mul_pos a pw,p.questions cap len cw,q.relax ?_ (p.send l).le ?_ ?_⟩
  · have v := (name (outerCharge k T i l)).pow (p.few len)
    exact (((name _).mul v).up (by unfold outerCharge;omega)).le
  · have v := mulPow (p.few len) (Nat.le_refl (2^lossCharge T i l))
    exact Nat.le_trans (addPow (Nat.le_refl _) v) (pow2 (by unfold lossCharge;omega))
  · rw [Nat.pow_succ'];exact Nat.le_refl _

theorem collect (num : a≤l*t) (cap : a*T≤2*k) : Bound k T (a*T) l := by
  induction l generalizing a with
  | zero =>
    rw [Nat.zero_mul] at num
    rw [Nat.eq_zero_of_le_zero num,Nat.zero_mul]
    exact p.first _
  | succ l ih =>
    rw [Nat.succ_mul] at num
    have u : a*T=(a-t)*T+min a t*T := by rw [←Nat.add_mul,show a-t+min a t=a by omega]
    rw [u] at cap ⊢
    exact p.attach cap (Nat.min_le_right _ _) (ih (by omega) (by omega))

theorem trials_bound : (trialsPerBatch T)^t ≤ 2^(8*T) := by
  have a := Nat.le_trans (show (6*T+1)*8≤64*k by have := p.cap;have := p.pk;omega)
    (times (by decide : 64≤2^6) k)
  apply Nat.le_trans (Nat.pow_le_pow_left a t)
  rw [← Nat.pow_mul,Nat.add_mul,Nat.mul_comm (ell k),← p.fit]
  exact pow2 (by have := p.short;omega)

end Plan
end
end Batches
end PathWeaverFormal.Alternating
