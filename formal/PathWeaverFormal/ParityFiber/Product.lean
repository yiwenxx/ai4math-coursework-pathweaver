import PathWeaverFormal.ParityFiber.Distance

/-!
Only the colours at distance two in a progression are compared.
The colours chosen on two different parity sections can be unrelated.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

/-- A bounded potential permits a small exceptional set of bad coordinates.
The inequality is additive under the Cartesian product. -/
def Budget (c : Row n → Row n → α) (F : Row n → Row n → Nat) :=
  ∀ x y u v, c x u=c x (plus u (plus x y)) → c y v=c y (plus v (plus x y)) →
    1024*(2*weight (plus x y) + F x (plus u (plus x y)) + F y v) ≤
      1024*(F x u + F y (plus v (plus x y))) + n

def Paints (n k : Nat) : Prop :=
  ∃ (α : Type) (L : List α) (c : Row n → Row n → α) (F : Row n → Row n → Nat),
    L.length=k ∧ (∀ x u, c x u∈L) ∧ (∀ x u, F x u≤n) ∧ Budget c F

def FarFree (c : Row n → Row n → α) :=
  ∀ x y u v, c x u=c x (plus u (plus x y)) → c y v=c y (plus v (plus x y)) →
    weight (plus x y)≤n/968

theorem refine_tags (h : Paints n k) :
    ∃ (α : Type) (L : List α) (c : Row n → Row n → α),
      L.length=k*2048 ∧ (∀ x u, c x u∈L) ∧ FarFree c := by
  obtain ⟨α,L,c,F,size,rng,cap,ok⟩ := h
  let R (a : Nat) := 2048*a/(n+1)
  have range (a : Nat) (ha : a≤n) : R a<2048 := by
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by omega)
  have close (a b : Nat) (e : R a=R b) : 2048*a ≤ 2048*b+n := by
    have g := Nat.mod_lt (2048*a) (show 0<n+1 by omega)
    have u := Nat.div_add_mod (2048*a) (n+1)
    unfold R at e
    rw [e] at u
    have j := Nat.mul_div_le (2048*b) (n+1)
    omega
  refine ⟨α × Nat,grid L (List.range 2048),fun x u => (c x u,R (F x u)),
    by rw [grid_length,size,List.length_range],fun x u =>
      grid_mem.mpr ⟨rng ..,List.mem_range.mpr (range _ (cap x u))⟩,?_⟩
  intro x y u v hu hv
  obtain ⟨a,b⟩ := Prod.mk.inj hu
  obtain ⟨d,e⟩ := Prod.mk.inj hv
  have g := ok x y u v a d
  have l := close _ _ b
  have r' := close _ _ e.symm
  omega

theorem large_sections {α : Type} {L : List α} {c : Row n → Row n → α}
    (len : L.length=k) (rng : ∀ x u, c x u∈L) (avoid : FarFree c)
    (big : k*(2*(ball n (lo n)).length)<2^n) :
    2^n ≤ (ball n (hi n)).length^2 * (ball n (n/968+1)).length := by
  have use (x : Row n) := pigeon (signs n) L (c x) (fun u _ => rng x u)
    (by rw [sign_len];exact Nat.pow_pos (by decide))
  let a x := Classical.choose (use x)
  let A (x : Row n) := pick (signs n) (fun u => c x u=a x)
  have size (x : Row n) : 2*(ball n (lo n)).length < (A x).length := by
    have z : (signs n).length ≤ L.length * (A x).length := (Classical.choose_spec (use x)).2
    rw [sign_len,len] at z
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le big z)
  have diff (x d : Row n) (e : Difference (A x) d) :
      ∃ u, c x u=c x (plus u d) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := e
    refine ⟨u,?_⟩
    rw [plus_right]
    exact (picked.mp hu).2.trans (picked.mp hv).2.symm
  obtain ⟨xs,nd,sep,cov⟩ := code n (n/968)
  apply Nat.le_trans cov
  apply Nat.mul_le_mul_right
  apply section_bound xs nd A (fun _ _ => nodup_pick _ (distinct n))
    (fun x _ => size x) (cutoffs n)
  intro x hx y hy h1 h2
  obtain ⟨u,hu⟩ := diff x _ h1
  obtain ⟨v,hv⟩ := diff y _ h2
  exact sep x hx y hy (avoid x y u v hu hv)

set_option exponentiation.threshold 2048 in
theorem bound_const (h : Paints n k) : 2^n≤k^121*(2048*2)^121 := by
  obtain ⟨α,L,c,len,rng,avoid⟩ := refine_tags h
  by_cases nz : n=0
  · subst n
    have p := List.length_pos_of_mem (rng (fun _ => false) (fun _ => false))
    rw [len] at p
    exact Nat.mul_pos (Nat.pow_pos (Nat.pos_of_mul_pos_right p)) (Nat.pow_pos (by decide))
  have bd : 2^n ≤ k*2048*(2*(ball n (lo n)).length) := by
    apply Nat.le_of_not_lt
    intro bad
    have e := Nat.pow_le_pow_left (large_sections len rng avoid bad) 968
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul] at e
    have q := Nat.le_trans e (Nat.mul_le_mul (small_twice n) (small_radius n))
    rw [← Nat.mul_pow] at q
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_left (by decide : 2^953*2^12 < 2^968) nz) q
  rw [←Nat.mul_assoc,Nat.mul_assoc k 2048] at bd
  have q := Nat.pow_le_pow_left bd 121
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul] at q
  have z := Nat.le_trans q (Nat.mul_le_mul_left _ (small_low n))
  rw [show 2^121=2*2^120 from Nat.pow_succ',Nat.mul_pow 2 (2^120)] at z
  exact Nat.le_of_mul_le_mul_right z (Nat.pow_pos (by decide))

theorem absorb {a b C : Nat} (all : ∀ t, a^t≤b^t*C) : a≤b := by
  apply Nat.le_of_not_lt
  intro lt
  have pos : 0<b := by
    have h := all 1
    simp only [Nat.pow_one] at h
    cases b
    · rw [Nat.zero_mul] at h;omega
    · omega
  have step (t : Nat) : b^t*(b+t)≤a^(t+1) := by
    induction t with
    | zero => simpa using Nat.le_of_lt lt
    | succ t ih =>
      rw [Nat.pow_succ a (t+1)]
      apply Nat.le_trans _ (Nat.mul_le_mul ih (show b+1≤a from lt))
      rw [Nat.pow_succ b t,Nat.mul_assoc,Nat.mul_assoc]
      rw [←Nat.add_assoc,Nat.mul_succ,Nat.mul_succ,Nat.mul_comm b (b+t)]
      exact Nat.mul_le_mul_left _ (by omega)
  let t := b*C+1
  have e := Nat.le_trans (step t) (all (t+1))
  rw [Nat.pow_succ b t,Nat.mul_assoc] at e
  have q := Nat.le_of_mul_le_mul_left e (Nat.pow_pos pos)
  unfold t at q
  omega

def front (m : Nat) (x : Row (n+m)) : Row n := fun i => x (Fin.castAdd m i)
def back (n : Nat) (x : Row (n+m)) : Row m := fun i => x (Fin.natAdd n i)

theorem weight_split (x : Row (n+m)) :
    weight x ≤ weight (front m x) + weight (back n x) := by
  let xs := (ind n).map (Fin.castAdd m) ++ (ind m).map (Fin.natAdd n)
  have sub : ind (n+m) ⊆ xs := by
    intro i _
    cases i using Fin.addCases with
    | left j => exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
    | right j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  have h := (nodup_pick (fun i => x i=true) (List.nodup_finRange (n+m))).length_le_of_subset
    (l₂:=pick xs (fun i => x i=true)) (fun {u} he =>
      picked.mpr ⟨sub (picked.mp he).1,(picked.mp he).2⟩)
  unfold xs at h
  rw [length_pick,length_pick,cnt_append,cnt_map,cnt_map] at h
  exact h

theorem combine (h : Paints n k) (e : Paints m t) : Paints (n+m) (k*t) := by
  obtain ⟨α,L,c,F,hL,rC,bC,hC⟩ := h
  obtain ⟨β,M,d,G,hM,rD,bD,hD⟩ := e
  let l : Row (n+m) → Row n := front m
  let j : Row (n+m) → Row m := back n
  refine ⟨α × β,grid L M,fun x u => (c (l x) (l u),d (j x) (j u)),
    fun x u => F (l x) (l u)+G (j x) (j u),
    by rw [grid_length,hL,hM],fun x u => grid_mem.mpr ⟨rC ..,rD ..⟩,
    fun x u => Nat.add_le_add (bC ..) (bD ..),?_⟩
  intro x y u v hu hv
  have a := hC (l x) (l y) (l u) (l v) (congrArg Prod.fst hu) (congrArg Prod.fst hv)
  have b := hD (j x) (j y) (j u) (j v) (congrArg Prod.snd hu) (congrArg Prod.snd hv)
  have f (x y : Row (n+m)) : l (plus x y)=plus (l x) (l y) := rfl
  have g (x y : Row (n+m)) : j (plus x y)=plus (j x) (j y) := rfl
  have z : weight (plus x y)≤weight (l (plus x y))+weight (j (plus x y)) := weight_split _
  simp only [f,g] at z ⊢
  omega

theorem tensor (h : Paints n k) (t : Nat) : Paints (n*t) (k^t) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero,Nat.pow_zero]
    exact ⟨Unit,[()],fun _ _ => (),fun _ _ => 0,rfl,by simp,by simp,
      fun x y _ _ _ _ => by dsimp only;have a := weight_le (plus x y);omega⟩
  | succ t ih => rw [Nat.mul_succ,Nat.pow_succ];exact combine ih h

theorem exponential (h : Paints n k) : 2^n ≤ k^121 := by
  apply absorb (C:=(2048*2)^121)
  intro t
  have a := bound_const (tensor h t)
  rw [Nat.pow_mul,← Nat.pow_mul k,Nat.mul_comm t,Nat.pow_mul k] at a
  exact a

end
end PathWeaverFormal.ParityFiber
