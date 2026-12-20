import PathWeaverFormal.EmpiricalTables

/-!
Common translated tuples. The ambient group enters only through injection,
containment and invariance of the incidence relation.
-/
namespace PathWeaverFormal.Empirical
open Classical FiniteTables Shell
variable {α β γ : Type} {m u : Nat}

/-- Integer pigeonhole principle, allowing a common factor on the total. -/
theorem heavy_row (xs : List α) (f : α → Nat) {a d : Nat}
    (pos : 0<a) (h : a ≤ d*total xs f) :
    ∃ x ∈ xs, a ≤ d*(xs.length*f x) := by
  apply Classical.byContradiction
  intro avoid
  have one : total xs (fun x => d*(xs.length*f x)) ≤ xs.length*(a-1) := by
    rw [← total_const]
    apply sum_on
    intro x hx
    have : ¬a≤d*(xs.length*f x) := fun le => avoid ⟨x,hx,le⟩
    omega
  rw [total_mul,total_mul,Nat.mul_left_comm] at one
  have ne : 0<xs.length := by
    cases xs with
    | nil => simp [total] at h;omega
    | cons => simp
  have := Nat.le_of_mul_le_mul_left one ne
  omega

theorem common (ys pool : List β) (ts : List γ) (ok : (Fin m → β) → Prop)
    (act : γ → β → β)
    (pos : 0<ys.length) (pt : 0<ts.length) (nd : ys.Nodup)
    (closed : ∀ z ∈ ts, ∀ y ∈ ys, act z y ∈ pool)
    (inj : ∀ z ∈ ts, Function.Injective (act z))
    (good : (samples ys m).length ≤ 2*cnt (samples ys m) ok) :
    ∃ w ∈ samples pool m, ∃ zs : List γ,
      zs ⊆ ts ∧ (ts.Nodup → zs.Nodup) ∧ 0<zs.length ∧
      ts.length*ys.length^m ≤ 2*(pool.length^m*zs.length) ∧
      ∀ z ∈ zs, ∃ v ∈ samples ys m, ok v ∧ (fun i => act z (v i))=w := by
  let vs := samples ys m
  let ws := samples pool m
  let seen (z : γ) (w : Fin m → β) :=
    ∃ v ∈ vs, ok v ∧ (fun i => act z (v i))=w
  have one (z : γ) (hz : z ∈ ts) : cnt vs ok ≤ cnt ws (seen z) := by
    apply cnt_inject (samples_nodup nd m) (fun v i => act z (v i))
    · intro v v' eq
      exact funext (fun i => inj _ hz (congrFun eq i))
    · intro v hv h
      exact ⟨mem_samples.mpr (fun i => closed _ hz _ (mem_samples.mp hv i)),v,hv,h,rfl⟩
  have bound : ts.length*ys.length^m ≤ 2*total ws (fun w => cnt ts (fun z => seen z w)) := by
    rw [← count_swap ts ws seen,← length_samples]
    apply Nat.le_trans (Nat.mul_le_mul_left _ good)
    rw [Nat.mul_left_comm,← total_const]
    exact Nat.mul_le_mul_left _ (sum_on _ _ _ one)
  have e := Nat.mul_pos pt (Nat.pow_pos (n := m) pos)
  obtain ⟨w,hw,le⟩ := heavy_row _ _ e bound
  let zs := ts.filter (fun z => @decide (seen z w) (propDecidable _))
  change ts.length*ys.length^m ≤ 2*((samples pool m).length*zs.length) at le
  rw [length_samples] at le
  refine ⟨w,hw,zs,(fun _ h => (List.mem_filter.mp h).1),fun nt => nt.filter _,?_,le,?_⟩
  · by_cases n : zs.length=0
    · rw [n,Nat.mul_zero,Nat.mul_zero] at le;omega
    · omega
  · intro z hz
    exact @of_decide_eq_true (seen z w) (propDecidable _) (List.mem_filter.mp hz).2

/-- The second good tuple is fixed. For every translation returning the
same tuple, at most 3/(1024·2^r) of all incidences can fail after translation. -/
theorem transferAt (r : Nat) (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (v w : Fin (trialsAt r u) → β)
    (hv : GoodAt r xs rs ys P v) (hw : GoodAt r xs rs ys P w)
    (shift : α → α) (nd : xs.Nodup) (inj : Function.Injective shift)
    (closed : ∀ x ∈ xs, shift x ∈ rs)
    (eq : ∀ x ∈ xs, ∀ i, P x (v i) ↔ P (shift x) (w i)) :
    (1024*2^r)*total xs (fun x => cnt ys (fun y => ¬P (shift x) y)) ≤
      3*(xs.length*ys.length) := by
  let low (x : α) := BadAt r ys P (shift x)
  let miss (x : α) := ¬acceptedAt r (P x) v
  let err (x : α) := low x ∧ acceptedAt r (P x) v
  have cap : (1024*2^r)*cnt xs err ≤ xs.length := by
    apply Nat.le_trans _ hw.2
    apply Nat.mul_le_mul_left
    apply cnt_inject nd shift inj
    intro x hx h
    refine ⟨closed _ hx,h.1,?_⟩
    unfold acceptedAt successes
    rw [cnt_congr _ (Q := fun i => ¬P x (v i))
      (fun i _ => not_congr (eq _ hx i).symm)]
    exact h.2
  have small : (1024*2^r)*cnt xs low ≤ 2*xs.length := by
    have a : cnt xs low ≤ cnt xs miss + cnt xs err := by
      apply Nat.le_trans _ (cnt_or _ _ _)
      apply cnt_mono
      intro x _ l
      by_cases h : acceptedAt r (P x) v
      · exact Or.inr ⟨l,h⟩
      · exact Or.inl h
    have b : (1024*2^r)*cnt xs miss ≤ xs.length := hv.1
    have e := Nat.mul_le_mul_left (1024*2^r) a
    rw [Nat.mul_add] at e
    omega
  let fails (x : α) := cnt ys (fun y => ¬P (shift x) y)
  have bound : total xs (fun x => (1024*2^r)*fails x) ≤
      total xs (fun x => ys.length+((1024*2^r)*ys.length)*(if low x then 1 else 0)) := by
    apply total_mono
    intro x
    split
    · rw [Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (cnt_le _ _)) (Nat.le_add_left _ _)
    · rename_i no
      have : ¬ys.length≤(1024*2^r)*fails x := no
      omega
  rw [total_mul,total_add,total_const,total_mul,← indicator] at bound
  have l := Nat.mul_le_mul_right ys.length small
  rw [Nat.mul_right_comm,Nat.mul_assoc 2] at l
  change (1024*2^r)*total xs fails ≤ _
  omega

/-- Uniform finite form of the translation lemma. The incidence relation in
the application is x-y ∈ S, the action y ↦ y+z and the shift x ↦ x+z-z₀. -/
theorem translationsAt (r : Nat) (hr : r≤u) (xs rs : List α) (ys pool : List β) (ts : List γ)
    (P : α → β → Prop) (act : γ → β → β) (diff : γ → γ → α → α)
    (px : 0<xs.length) (py : 0<ys.length) (pt : 0<ts.length) (hu : 0<u)
    (nx : xs.Nodup) (ny : ys.Nodup) (nt : ts.Nodup)
    (image : ∀ z ∈ ts, ∀ y ∈ ys, act z y ∈ pool)
    (inj : ∀ z ∈ ts, Function.Injective (act z))
    (shifts : ∀ z ∈ ts, ∀ t ∈ ts, Function.Injective (diff z t) ∧
      (∀ x ∈ xs, diff z t x ∈ rs) ∧
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ y' ∈ ys, act z y=act t y' → (P x y ↔ P (diff z t x) y')))
    (levels : Layers xs rs ys P u)
    (hit : 2^(31+2*r) * total xs (fun x => cnt ys (fun y => ¬P x y)) ≤ xs.length*ys.length) :
    ∃ zs : List γ, zs ⊆ ts ∧ zs.Nodup ∧
      ts.length*ys.length^(trialsAt r u) ≤ 2*(pool.length^(trialsAt r u)*zs.length) ∧
      ∃ t ∈ zs, ∀ z ∈ zs,
        (1024*2^r)*total xs (fun x => cnt ys (fun y => ¬P (diff z t x) y)) ≤
        3*(xs.length*ys.length) := by
  obtain ⟨_,_,zs,sub,nd,pos,bound,seen⟩ :=
    common ys pool ts _ act py pt ny image inj (manyAt r hr xs rs ys P px py hu levels hit)
  have ht := List.getElem_mem pos
  obtain ⟨w,hw,gw,ew⟩ := seen _ ht
  refine ⟨zs,sub,nd nt,bound,_,ht,?_⟩
  intro z hz
  obtain ⟨v,hv,gv,ev⟩ := seen _ hz
  obtain ⟨si,sc,inv⟩ := shifts z (sub hz) _ (sub ht)
  apply transferAt r _ _ _ P v w gv gw _ nx si sc
  intro x hx i
  exact inv x hx _ (mem_samples.mp hv i) _ (mem_samples.mp hw i) (congrFun (ev.trans ew.symm) i)

theorem transfer (xs rs : List α) (ys : List β) (P : α → β → Prop)
    (v w : Fin (observations u) → β)
    (hv : Good xs rs ys P v) (hw : Good xs rs ys P w)
    (shift : α → α) (nd : xs.Nodup) (inj : Function.Injective shift)
    (closed : ∀ x ∈ xs, shift x ∈ rs)
    (eq : ∀ x ∈ xs, ∀ i, P x (v i) ↔ P (shift x) (w i)) :
    1024*total xs (fun x => cnt ys (fun y => ¬P (shift x) y)) ≤
      3*(xs.length*ys.length) := by
  exact transferAt 0 xs rs ys P v w hv hw shift nd inj closed eq

theorem translations (xs rs : List α) (ys pool : List β) (ts : List γ)
    (P : α → β → Prop) (act : γ → β → β) (diff : γ → γ → α → α)
    (px : 0<xs.length) (py : 0<ys.length) (pt : 0<ts.length) (hu : 0<u)
    (nx : xs.Nodup) (ny : ys.Nodup) (nt : ts.Nodup)
    (image : ∀ z ∈ ts, ∀ y ∈ ys, act z y ∈ pool)
    (inj : ∀ z ∈ ts, Function.Injective (act z))
    (shifts : ∀ z ∈ ts, ∀ t ∈ ts, Function.Injective (diff z t) ∧
      (∀ x ∈ xs, diff z t x ∈ rs) ∧
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ y' ∈ ys, act z y=act t y' → (P x y ↔ P (diff z t x) y')))
    (levels : Layers xs rs ys P u)
    (hit : 2^31 * total xs (fun x => cnt ys (fun y => ¬P x y)) ≤ xs.length*ys.length) :
    ∃ zs : List γ, zs ⊆ ts ∧ zs.Nodup ∧
      ts.length*ys.length^(observations u) ≤ 2*(pool.length^(observations u)*zs.length) ∧
      ∃ t ∈ zs, ∀ z ∈ zs,
        1024*total xs (fun x => cnt ys (fun y => ¬P (diff z t x) y)) ≤
        3*(xs.length*ys.length) := by
  exact translationsAt 0 (Nat.zero_le _) xs rs ys pool ts P act diff px py pt hu nx ny nt image inj shifts levels hit

#print axioms translations
end PathWeaverFormal.Empirical
