import PathWeaverFormal.EmpiricalTables
import PathWeaverFormal.Alternating.Radix

/-! Choose a table of labels covering most of any prescribed list. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette IsolatedSamples Empirical

namespace Routes
variable {α β : Type} {m n d s g u U V w Q R t k B H D : Nat}

theorem pick (xs : List α) (ys : List β) (E : β → α → Prop)
    (full : 0<xs.length) (low : ∀ y ∈ ys, Q*cnt xs (E y)≤xs.length) :
    ∃ v, Q*cnt ys (fun y => E y v)≤ys.length := by
  have up := sum_on ys _ (fun _ => xs.length) low
  rw [total_mul,count_swap,total_const,Nat.mul_comm ys.length] at up
  apply Classical.byContradiction
  intro no
  have hi (v) : ys.length+1≤Q*cnt ys (fun y => E y v) :=
    Nat.lt_of_not_ge (fun z => no ⟨v,z⟩)
  have le := total_mono xs hi
  rw [total_const,total_mul] at le
  have := Nat.le_trans le up
  rw [Nat.mul_succ] at this
  omega

def repeatCount (t : Nat) := 4*(t+1)

def works (ok mark : α → Prop) (v : Fin (repeatCount t) → α) :=
  (∃ i, ok (v i)) ∧ ¬∃ i, mark (v i)

theorem amplify (xs : List α) (ok mark : α → Prop)
    (positive : 0<xs.length) (high : xs.length≤4*cnt xs ok)
    (rare : 4*2^t*repeatCount t*cnt xs mark≤2*xs.length) :
    2^t*cnt (samples xs (repeatCount t)) (fun v => ¬works ok mark v)≤
      (samples xs (repeatCount t)).length := by
  let ys := samples xs (repeatCount t)
  let A (v : Fin (repeatCount t) → α) := ∀ i, ¬ok (v i)
  let B' (v : Fin (repeatCount t) → α) := ∃ i, mark (v i)
  have miss : 2*2^t*cnt ys A≤ys.length := by
    have complete := cnt_neg xs ok
    have le := half (by decide : 0<4) (Nat.le_trans (Nat.le_of_eq complete) high)
    rw [complete] at le
    unfold ys A
    rw [cnt_all xs (fun x => ¬ok x),length_samples,repeatCount,Nat.pow_mul,Nat.pow_mul xs.length,
      Nat.mul_comm 2,← Nat.pow_succ,← Nat.mul_pow]
    exact Nat.pow_le_pow_left le _
  have danger : 2*2^t*cnt ys B'≤ys.length := by
    have h := any_bound xs mark (repeatCount t)
    apply Nat.le_of_mul_le_mul_right _ positive
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm ys.length]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_assoc,Nat.mul_assoc] at rare
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  have sub : cnt ys (fun v => ¬works ok mark v) ≤ cnt ys A + cnt ys B' := by
    apply Nat.le_trans _ (cnt_or ys A B')
    apply cnt_mono
    intro v _ bad
    by_cases hit : B' v
    · exact Or.inr hit
    exact Or.inl (fun i h => bad ⟨⟨i,h⟩,hit⟩)
  apply Nat.le_trans (Nat.mul_le_mul_left _ sub)
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at miss danger
  change _ ≤ ys.length
  omega
def slots (t g k C : Nat) := repeatCount t*(8*buckets g k C)

theorem post {C : Nat} (xs : List β) (X : β → Point n)
    (hn : 0<n) (hg : 0<g) (hw : 0<w) (hk : 0<k) (dim : n≤k^2)
    (budget : 4*2^t*repeatCount t≤q g) (bound : ∀ x ∈ xs, Inside B (X x)) :
    ∃ (F : β → Fin (slots t g k C)) (good : β → Prop) (trigger : Point n → Prop),
      2^t*cnt xs (fun x => ¬good x)≤xs.length ∧
      (∀ x, good x → ¬trigger (X x)) ∧
      ∀ a b c z, Line (X a) (X b) (X c) (X z) → w≤dist (X b) (X c) →
        dist (X b) (X c)≤C*w → good a → good z → F a=F z → trigger (X b) := by
  obtain ⟨A,pool,ok,mark,label,nonempty,est,detect⟩ := detectors hn hg hw C B hk dim
  let E (x : β) (v : Fin (repeatCount t) → A) := ¬works (ok (X x)) (mark (X x)) v
  have le (x) (hx : x ∈ xs) : 2^t*cnt (samples pool (repeatCount t)) (E x)≤
      (samples pool (repeatCount t)).length := by
    obtain ⟨high,low⟩ := est _ (bound x hx)
    exact amplify _ _ _ nonempty high (Nat.le_trans (Nat.mul_le_mul_right _ budget) low)
  obtain ⟨v,h⟩ := pick _ _ E (by rw [length_samples];exact Nat.pow_pos nonempty) le
  let good (x : β) := works (ok (X x)) (mark (X x)) v
  let i (x : β) := if h : good x then Classical.choose h.1 else ⟨0,by unfold repeatCount;omega⟩
  have valid (x) (hx : good x) : ok (X x) (v (i x)) := by
    unfold i
    rw [dite_eq_left hx]
    exact Classical.choose_spec hx.1
  refine ⟨fun x => join (i x) (label (X x) (v (i x))),good,fun p => ∃ j, mark p (v j),
    h,fun _ hx => hx.2,?_⟩
  intro a b c z line lo hi ha hz eq
  obtain ⟨ix,tag⟩ := join_inj eq
  refine ⟨i a,detect _ _ _ _ _ line lo hi (valid a ha) ?_ ?_⟩
  · rw [ix];exact valid z hz
  · rw [tag,ix]

end Routes
end PathWeaverFormal.Alternating

