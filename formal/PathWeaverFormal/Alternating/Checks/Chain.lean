import PathWeaverFormal.Alternating.Checks.Parameters

/-! Build all levels on the original integer vectors, postponing each carry check. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Routes Spread Batches Cascade

namespace Checks
noncomputable section
variable {α β : Type} {D B m n s g u U V w Q R t k r H h L J d : Nat}

variable {i : Nat} {xs : List β} {M : Rel β}

def Level (xs : List β) (M : Rel β) (k i n m B : Nat) :=
  ∃ (X : β → Cloud m n) (w : Nat), 0<w ∧ w≤(2^(14*k))^i ∧
    Fits M X B ∧ (∀ x∈xs, Box B (X x)) ∧
    Reports xs M X (fanIn k) (colors k^i) (colors k) (responses k^i) w
      (2^precision k) (i*allowance k)

theorem add_level (hk : 4≤k) (hi : i+1≤6*k)
    (p : Level xs M k i (n*2) (width k i) B)
    (u : Sensor n (fanIn k*B) (width k i*2+2^(i+1)) (colors k) (colors k)
      (2^precision k) (allowance k)) :
    Level xs M k (i+1) n (width k i*2+2^(i+1)) (fanIn k*B) := by
  obtain ⟨f,iso⟩ := table hk hi
  obtain ⟨X,w,pw,wle,fit,bound,report⟩ := p
  have pj : 0<fanIn k := Nat.two_pow_pos _
  let Y (x : β) := expand f (X x)
  have lift (x) (h : Box B (X x)) : Box (fanIn k*B) (Y x) := expand_bounded pj h
  have ok : Fits M Y (fanIn k*B) := by
    intro a b c z l
    obtain ⟨sa,sb,sc,sz,line⟩ := fit a b c z l
    exact ⟨lift _ sa,lift _ sb,lift _ sc,lift _ sz,expand_line line⟩
  have good (x) (hx : x∈xs) := lift x (bound x hx)
  have pos : 0<indices k i := Nat.mul_pos
    (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  refine ⟨Y,w*indices k i,Nat.mul_pos pw pos,?_,ok,good,?_⟩
  · rw [Nat.pow_succ _ i]
    exact Nat.mul_le_mul wle (index_bound hk hi)
  rw [Nat.pow_succ (colors k),Nat.pow_succ (responses k),Nat.succ_mul i]
  exact report.step pj (copies_width hk i) iso ok good u

theorem chain {Z : β → Point (dim k)} (hk : 4≤k) (hi : i≤6*k)
    (bound : ∀ x∈xs, Inside (root k) (Z x)) :
    Level xs (restricted xs (aligned Z)) k i (lengthAt k i) (width k i) (rangeAt k i) := by
  induction i with
  | zero =>
    rw [rangeAt,Nat.pow_zero,Nat.one_mul]
    unfold Level
    simp only [Nat.pow_zero,Nat.zero_mul]
    refine ⟨fun x _ => Z x,1,by decide,Nat.le_refl _,?_,fun x hx _ => bound x hx,?_⟩
    · rintro a b c z ⟨ha,hb,hc,hz,line,_⟩
      exact ⟨fun _ => bound a ha,fun _ => bound b hb,fun _ => bound c hc,
        fun _ => bound z hz,fun _ => line⟩
    exact start xs (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  | succ i ih =>
    have prev := ih (by omega)
    rw [len_step hi] at prev
    have h := all_sensors hk hi
    have eq : rangeAt k (i+1)=fanIn k*rangeAt k i := by rw [rangeAt,rangeAt,Nat.pow_succ',Nat.mul_assoc]
    rw [eq,width_step] at h ⊢
    exact add_level hk hi prev h

end
end Checks
end PathWeaverFormal.Alternating
