import PathWeaverFormal.PrimeProgression

/-!
A polynomial window for primes 1 mod 30. For each prime, synthetic division
at a point of maximal valuation charges one exceptional value per degree.
The other contributions divide products of differences. This accounts for
all prime powers together, including those larger than the sampling interval.
-/
namespace PathWeaverFormal.QuantitativePrimeProgression
open PrimeResidues PrimeProgression

private theorem euclid {p a b : Nat} (hp : IsPrime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with e|e
  · right
    have := (Nat.dvd_gcd_mul_iff_dvd_mul).mpr h
    simpa [e] using this
  · left
    exact e ▸ Nat.gcd_dvd_right p a

private theorem splitPower {p : Nat} (hp : IsPrime p) (n : Nat) (hn : 0<n) :
    ∃ k r : Nat, n = p^k*r ∧ ¬p ∣ r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm : 0<m := Nat.pos_of_mul_pos_left hn
      have lt : m < p*m := by
        simpa using Nat.mul_lt_mul_of_pos_right hp.1 hm
      obtain ⟨k,r,e,nd⟩ := ih m lt hm
      exact ⟨k+1,r,by rw [e,Nat.pow_succ',Nat.mul_assoc],nd⟩
    · exact ⟨0,n,by simp,h⟩

private noncomputable def v (p n : Nat) : Nat := by
  classical
  exact if h : IsPrime p ∧ 0<n then Classical.choose (splitPower h.1 n h.2) else 0

private theorem spec {p n : Nat} (hp : IsPrime p) (hn : 0<n) :
    ∃ r, n = p^(v p n)*r ∧ ¬p ∣ r := by
  unfold v
  rw [dite_eq_left (And.intro hp hn)]
  exact Classical.choose_spec (splitPower hp n hn)

private theorem powerDvd {p n : Nat} (hp : IsPrime p) (hn : 0<n) :
    p^(v p n) ∣ n := by
  obtain ⟨r,e,_⟩ := spec hp hn
  exact ⟨r,e⟩

private theorem leV {p n k : Nat} (hp : IsPrime p) (hn : 0<n) (h : p^k ∣ n) :
    k ≤ v p n := by
  obtain ⟨r,e,nd⟩ := spec hp hn
  apply Classical.byContradiction
  intro bad
  have d := Nat.dvd_trans (Nat.pow_dvd_pow p (show v p n + 1 ≤ k by omega)) h
  rw [Nat.pow_succ] at d
  have d : p^(v p n)*p ∣ p^(v p n)*r := Nat.dvd_trans d (show n ∣ p^v p n*r by rw [← e]; exact Nat.dvd_refl _)
  exact nd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (show 0<p by have := hp.1; omega)) d)

private theorem vMul {p a b : Nat} (hp : IsPrime p) (ha : 0<a) (hb : 0<b) :
    v p (a*b) = v p a + v p b := by
  obtain ⟨r,e,nr⟩ := spec hp ha
  obtain ⟨s,f,ns⟩ := spec hp hb
  have eq : a*b = p^(v p a + v p b)*(r*s) := by
    rw [Nat.pow_add,Nat.mul_mul_mul_comm,← e,← f]
  apply Nat.le_antisymm _ (leV hp (Nat.mul_pos ha hb) ⟨_,eq⟩)
  apply Classical.byContradiction
  intro bad
  have d := Nat.dvd_trans (Nat.pow_dvd_pow p (show v p a + v p b + 1 ≤ v p (a*b) by omega))
    (powerDvd hp (Nat.mul_pos ha hb))
  rw [Nat.pow_succ,eq] at d
  exact ns ((euclid hp (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (show 0<p by have := hp.1; omega)) d)).resolve_left nr)

private theorem vZero {p a : Nat} (hp : IsPrime p) (ha : 0<a) (nd : ¬p ∣ a) :
    v p a = 0 := by
  cases e : v p a with
  | zero => rfl
  | succ k =>
    exact False.elim (nd (Nat.dvd_trans (show p ∣ p^(k+1) by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
      (e ▸ powerDvd hp ha)))

private def prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prod f n * f n

private theorem prodLe {f g : Nat → Nat} {n : Nat} (h : ∀ i, i<n → f i ≤ g i) :
    prod f n ≤ prod g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.mul_le_mul (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem prodMul (f g : Nat → Nat) (n : Nat) :
    prod (fun i => f i * g i) n = prod f n * prod g n := by
  induction n with
  | zero => simp [prod]
  | succ n ih => rw [prod,ih,prod,prod,Nat.mul_mul_mul_comm]

private theorem prodConst (a n : Nat) : prod (fun _ => a) n = a^n := by
  induction n with
  | zero => simp [prod]
  | succ n ih => rw [prod,ih,Nat.pow_succ]

private theorem prodPos {f : Nat → Nat} {n : Nat} (h : ∀ i, i<n → 0<f i) :
    0<prod f n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem partProd {p n : Nat} (hp : IsPrime p) (f : Nat → Nat)
    (h : ∀ i, i<n → 0<f i) :
    prod (fun i => p^(v p (f i))) n = p^(v p (prod f n)) := by
  induction n with
  | zero =>
    have one : ¬p ∣ 1 := fun d => Nat.not_le_of_lt hp.1 (Nat.le_of_dvd Nat.one_pos d)
    simp [prod,vZero hp Nat.one_pos one]
  | succ n ih =>
    have ht : ∀ i, i<n → 0<f i := fun i hi => h i (by omega)
    rw [prod,ih ht,prod,vMul hp (prodPos ht) (h n (by omega)),Nat.pow_add]

-- Reassemble the prime parts up to a cutoff, without assuming unique factorization.
private noncomputable def weight (a : Nat) : Nat → Nat
  | 0 => 1
  | m+1 => by
    classical
    exact weight a m * (if IsPrime (m+1) then (m+1)^v (m+1) a else 1)

private theorem weightMul {a b : Nat} (ha : 0<a) (hb : 0<b) (m : Nat) :
    weight (a*b) m = weight a m * weight b m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [weight,ih,weight,weight]
    split
    · rename_i hp
      rw [vMul hp ha hb,Nat.pow_add,Nat.mul_mul_mul_comm]
    · simp

private theorem weightPrime {p : Nat} (hp : IsPrime p) (m : Nat) :
    weight p m = if p≤m then p else 1 := by
  have pos := hp.1
  induction m with
  | zero => simp [weight,show ¬p≤0 by omega]
  | succ m ih =>
    rw [weight,ih]
    by_cases e : p=m+1
    · subst p
      have vp : v (m+1) (m+1) = 1 := by
        have lo := leV hp (show 0<m+1 by omega) (show (m+1)^1 ∣ m+1 by simp)
        have hi := Nat.le_of_dvd (show 0<m+1 by omega) (powerDvd hp (by omega : 0<m+1))
        have lt : v (m+1) (m+1) < 2 := by
          apply Classical.byContradiction
          intro h
          have le := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<m+1) (by omega : 2≤v (m+1) (m+1))) hi
          rw [Nat.pow_two] at le
          have := Nat.mul_lt_mul_of_pos_right pos (by omega : 0<m+1)
          omega
        omega
      simp [hp,vp,show ¬m+1≤m by omega]
    · simp only [show p≤m+1 ↔ p≤m by omega]
      by_cases h : IsPrime (m+1)
      · have nd : ¬m+1 ∣ p := fun d => by
          have := h.1
          rcases hp.2 _ d with u|u <;> omega
        simp [h,vZero h (by omega : 0<p) nd]
      · simp [h]

private theorem weights {a : Nat} (ha : 0<a) (m : Nat) :
    weight a m ≤ a ∧ ((∀ p, IsPrime p → p ∣ a → p≤m) → weight a m = a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases one : a=1
    · subst a
      clear ih
      have eq : weight 1 m = 1 := by
        induction m with
        | zero => rfl
        | succ m ih' =>
          rw [weight,ih']
          split
          · rename_i hp
            rw [vZero hp Nat.one_pos (fun d => Nat.not_le_of_lt hp.1 (Nat.le_of_dvd Nat.one_pos d))]
            simp
          · rfl
      simp [eq]
    obtain ⟨p,hp,d⟩ := prime_factor a (by omega)
    obtain ⟨b,rfl⟩ := d
    have hb := Nat.pos_of_mul_pos_left ha
    have h := ih b (by simpa using Nat.mul_lt_mul_of_pos_right hp.1 hb) hb
    have pos := hp.1
    rw [weightMul (by omega) hb,weightPrime hp]
    refine ⟨Nat.mul_le_mul (by split <;> omega) h.1,fun smooth => ?_⟩
    rw [ite_eq_left (smooth p hp (Nat.dvd_mul_right _ _)),h.2 (fun q hq dq =>
      smooth q hq (Nat.dvd_mul_left_of_dvd dq _))]

private theorem combine {a b c m : Nat} (ha : 0<a) (hb : 0<b)
    (smooth : ∀ p, IsPrime p → p ∣ a → p≤m)
    (localBound : ∀ p, IsPrime p → p^v p a ≤ p^v p b * c) (hc : 0<c) :
    a ≤ b*c^m := by
  have bound (k : Nat) : weight a k ≤ weight b k * c^k := by
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      rw [weight,weight,Nat.pow_succ,Nat.mul_mul_mul_comm (weight b k)]
      apply Nat.mul_le_mul ih
      split
      · exact localBound _ (by assumption)
      · omega
  have h := bound m
  rw [(weights ha m).2 smooth] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (weights hb m).1)

private def poly (x : Nat) : List Nat → Nat
  | [] => 1
  | a::cs => a + x * poly x cs

private def quotAt (r : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | _::b::cs => poly r (b::cs) :: quotAt r (b::cs)

private theorem qlen (r a : Nat) (cs : List Nat) :
    (quotAt r (a::cs)).length = cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons b cs ih => simp [quotAt,ih]

private theorem polyPos {x : Nat} (hx : 0<x) (cs : List Nat) : 0<poly x cs := by
  induction cs with
  | nil => exact Nat.one_pos
  | cons a cs ih =>
    rw [poly]
    exact Nat.add_pos_right _ (Nat.mul_pos hx ih)

private theorem difference (r x a : Nat) (cs : List Nat) :
    poly x (a::cs) + r * poly x (quotAt r (a::cs)) =
    poly r (a::cs) + x * poly x (quotAt r (a::cs)) := by
  induction cs generalizing a with
  | nil => simp [poly,quotAt]; omega
  | cons b cs ih =>
    have h := congrArg (x * ·) (ih b)
    change a+x*poly x (b::cs) + r*(poly r (b::cs)+x*poly x (quotAt r (b::cs))) =
      a+r*poly r (b::cs) + x*(poly r (b::cs)+x*poly x (quotAt r (b::cs)))
    grind only

private def fac (n : Nat) := prod (fun i => i+1) n

private theorem facPos (n : Nat) : 0<fac n :=
  prodPos (f := fun i => i+1) (fun _ _ => Nat.succ_pos _)

private theorem facMono {i n : Nat} (h : i≤n) : fac i ∣ fac n := by
  induction n with
  | zero => simp [show i=0 by omega]
  | succ n ih =>
    by_cases e : i=n+1
    · simp [e]
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

private def gap (j i : Nat) := if i=j then 1 else (i-j)+(j-i)

private theorem gapPos (j i : Nat) : 0<gap j i := by unfold gap; split <;> omega

private theorem reverseProd (j : Nat) : prod (gap j) j = fac j := by
  have shift (k n : Nat) : prod (gap (k+1)) (n+1) = (k+1)*prod (gap k) n := by
    induction n with
    | zero => simp [prod,gap]
    | succ n ih =>
      rw [prod,ih,prod,Nat.mul_assoc]
      simp [gap]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [shift,ih,Nat.mul_comm]
    rfl

private theorem gapDvd {j n : Nat} (h : j<n) : prod (gap j) n ∣ fac n * fac n := by
  have eq (k : Nat) : prod (gap j) (j+1+k) = fac j * fac k := by
    induction k with
    | zero =>
      rw [Nat.add_zero,prod,reverseProd]
      simp [gap,fac,prod]
    | succ k ih =>
      rw [← Nat.add_assoc,prod,ih,Nat.mul_assoc]
      have e : gap j (j+1+k) = k+1 := by unfold gap; split <;> omega
      rw [e]
      rfl
  have e := eq (n-(j+1))
  rw [show j+1+(n-(j+1))=n by omega] at e
  rw [e]
  exact Nat.mul_dvd_mul (facMono (by omega)) (facMono (by omega))

private def point (x i : Nat) := 30*(x+i)
private def dist (j i : Nat) := 30 * gap j i
private def cost (n : Nat) := 30^n * (fac n * fac n)

private theorem distPos (j i : Nat) : 0<dist j i :=
  Nat.mul_pos (by decide) (gapPos j i)

private theorem costPos (n : Nat) : 0<cost n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (facPos _) (facPos _))

private theorem distDvd {j n : Nat} (h : j<n) : prod (dist j) n ∣ cost n := by
  unfold cost dist
  rw [prodMul (fun _ => 30) (gap j),prodConst]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) (gapDvd h)

private theorem pivotDvd {d x i j a : Nat} {cs : List Nat} (ne : i≠j)
    (hi : d ∣ poly (point x i) (a::cs)) (hj : d ∣ poly (point x j) (a::cs)) :
    d ∣ dist j i * poly (point x i) (quotAt (point x j) (a::cs)) := by
  let q := poly (point x i) (quotAt (point x j) (a::cs))
  have e := difference (point x j) (point x i) a cs
  by_cases lt : i<j
  · have eq : point x j = point x i + dist j i := by
      unfold point dist gap; split <;> omega
    have h : poly (point x i) (a::cs) + dist j i*q = poly (point x j) (a::cs) := by
      have s : point x j*q = point x i*q + dist j i*q := by rw [eq,Nat.add_mul]
      change _ + point x j*q = _ + point x i*q at e
      omega
    exact (Nat.dvd_add_iff_right hi).mpr (h ▸ hj)
  · have eq : point x i = point x j + dist j i := by
      unfold point dist gap; split <;> omega
    have h : poly (point x j) (a::cs) + dist j i*q = poly (point x i) (a::cs) := by
      have s : point x i*q = point x j*q + dist j i*q := by rw [eq,Nat.add_mul]
      change _ + point x j*q = _ + point x i*q at e
      omega
    exact (Nat.dvd_add_iff_right hj).mpr (h ▸ hi)

private theorem maximum (f : Nat → Nat) {n : Nat} (hn : 0<n) :
    ∃ j, j<n ∧ ∀ i, i<n → f i ≤ f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · exact ⟨0,by omega,fun i hi => by rw [show i=0 by omega]; omega⟩
    obtain ⟨j,hj,m⟩ := ih (by omega)
    by_cases le : f n ≤ f j
    · exact ⟨j,by omega,fun i hi => if e : i=n then e ▸ le else m i (by omega)⟩
    · exact ⟨n,by omega,fun i hi => if e : i=n then by rw [e]; omega else
        Nat.le_trans (m i (by omega)) (by omega)⟩

private theorem single (j c n : Nat) (hc : 0<c) :
    prod (fun i => if i=j then c else 1) n ≤ c := by
  suffices prod (fun i => if i=j then c else 1) n = if j<n then c else 1 by
    rw [this]; split <;> omega
  induction n with
  | zero => simp [prod]
  | succ n ih => rw [prod,ih]; split <;> split <;> split <;> (try simp) <;> omega

private noncomputable def clipped (p k x : Nat) (cs : List Nat) (i : Nat) :=
  p^min k (v p (poly (point x i) cs))

/-- At a pivot j, take the full cap. At any other i the clipped part is
    bounded by the product of the distance part and the clipped quotient part.
    Clipping keeps every later pivot within the initial size bound. -/
private theorem clippedBound {p k x n : Nat} (hp : IsPrime p) (hx : 0<x) (hn : 0<n)
    (cs : List Nat) :
    prod (clipped p k x cs) n ≤ (p^k * p^v p (cost n))^cs.length := by
  have pp : 0<p := by have := hp.1; omega
  have px (i : Nat) : 0<point x i := by unfold point; omega
  generalize eq : cs.length = l
  induction l using Nat.strongRecOn generalizing cs with
  | ind l ih =>
    subst l
    cases cs with
    | nil =>
      have one : ¬p ∣ 1 := fun d => Nat.not_le_of_lt hp.1 (Nat.le_of_dvd Nat.one_pos d)
      unfold clipped
      simp [poly,vZero hp Nat.one_pos one,prodConst]
    | cons a cs =>
      let f i := poly (point x i) (a::cs)
      obtain ⟨j,hj,m⟩ := maximum (fun i => v p (f i)) hn
      let qs := quotAt (point x j) (a::cs)
      have len : qs.length = cs.length := qlen _ _ _
      have next := ih qs.length (by simp [len]) qs rfl
      let exception i := if i=j then p^k else 1
      let parts i := p^v p (dist j i)
      have bound (i : Nat) (hi : i<n) :
          clipped p k x (a::cs) i ≤ exception i * parts i * clipped p k x qs i := by
        have t : min k (v p (f i)) ≤ (if i=j then k else 0) + v p (dist j i) +
            min k (v p (poly (point x i) qs)) := by
          split
          · omega
          · rename_i ne
            have dj : p^v p (f i) ∣ f j :=
              Nat.dvd_trans (Nat.pow_dvd_pow p (m i hi)) (powerDvd hp (polyPos (px j) _))
            have d : p^v p (f i) ∣ dist j i * poly (point x i) qs :=
              pivotDvd ne (powerDvd hp (polyPos (px i) _)) dj
            have h := leV hp (Nat.mul_pos (distPos j i) (polyPos (px i) qs)) d
            rw [vMul hp (distPos j i) (polyPos (px i) qs)] at h
            omega
        have s := Nat.pow_le_pow_right pp t
        rw [Nat.pow_add,Nat.pow_add] at s
        unfold exception parts clipped
        split <;> rename_i e <;> simpa [e,f] using s
      have d : prod parts n ≤ p^v p (cost n) := by
        unfold parts
        rw [partProd hp (dist j) (fun i _ => distPos j i)]
        exact Nat.pow_le_pow_right pp (leV hp (costPos n)
          (Nat.dvd_trans (powerDvd hp (prodPos (f := dist j) (fun i _ => distPos j i))) (distDvd hj)))
      rw [List.length_cons,Nat.pow_succ',← len]
      apply Nat.le_trans (prodLe bound)
      rw [prodMul (fun i => exception i * parts i) (clipped p k x qs),prodMul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (single j _ _ (Nat.pow_pos pp)) d) next

private theorem partPow {p a : Nat} (hp : IsPrime p) (ha : 0<a) (n : Nat) :
    p^v p (a^n) = (p^v p a)^n := by
  induction n with
  | zero =>
    have one : ¬p ∣ 1 := fun d => Nat.not_le_of_lt hp.1 (Nat.le_of_dvd Nat.one_pos d)
    simp [vZero hp Nat.one_pos one]
  | succ n ih =>
    rw [Nat.pow_succ a,vMul hp (Nat.pow_pos ha) ha,Nat.pow_add,ih,Nat.pow_succ]

/-- If every prime factor is at most m, the exceptional values cost at most
    c per prime and degree. The common distance cost is charged only once per degree. -/
private theorem smoothBound {m n x c : Nat} (hn : 0<n) (hx : 0<x) (hc : 0<c)
    (cs : List Nat) (upper : ∀ i, i<n → poly (point x i) cs ≤ c)
    (smooth : ∀ p, IsPrime p → p ∣ prod (fun i => poly (point x i) cs) n → p≤m) :
    prod (fun i => poly (point x i) cs) n ≤ (cost n)^cs.length * (c^cs.length)^m := by
  let f i := poly (point x i) cs
  have pos (i : Nat) : 0<f i := polyPos (by unfold point; omega) cs
  apply combine (prodPos (fun i _ => pos i)) (Nat.pow_pos (costPos n)) smooth _ (Nat.pow_pos hc)
  intro p hp
  obtain ⟨j,hj,hmax⟩ := maximum (fun i => v p (f i)) hn
  have eq : clipped p (v p (f j)) x cs = fun i => p^min (v p (f j)) (v p (f i)) := rfl
  rw [← partProd hp f (fun i _ => pos i),partPow hp (costPos n)]
  apply Nat.le_trans _ (show (p^v p (f j) * p^v p (cost n))^cs.length ≤ _ from by
    rw [Nat.mul_comm,Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_trans (Nat.le_of_dvd (pos j) (powerDvd hp (pos j))) (upper j hj)) _))
  apply Nat.le_trans _ (clippedBound hp hx hn cs)
  rw [eq]
  apply prodLe
  intro i hi
  simp [Nat.min_eq_right (hmax i hi)]

private theorem factorProd {p n : Nat} {f : Nat → Nat} (hp : IsPrime p) (d : p ∣ prod f n) :
    ∃ i, i<n ∧ p ∣ f i := by
  induction n with
  | zero => exact False.elim (Nat.not_le_of_lt hp.1 (Nat.le_of_dvd Nat.one_pos d))
  | succ n ih =>
    rcases euclid hp d with h|h
    · obtain ⟨i,hi,di⟩ := ih h
      exact ⟨i,by omega,di⟩
    · exact ⟨n,by omega,h⟩

private def coeffs : List Nat := [1,4,14,28,39,36,21,7]

private theorem polyBounds (y : Nat) (cs : List Nat) (h : ∀ a ∈ cs, a≤40) :
    y^cs.length ≤ poly y cs ∧ poly y cs ≤ (y+40)^cs.length := by
  induction cs with
  | nil => simp [poly]
  | cons a cs ih =>
    have ha := h a (by simp)
    obtain ⟨lo,up⟩ := ih (fun b hb => h b (by simp [hb]))
    rw [List.length_cons,poly,Nat.pow_succ',Nat.pow_succ',Nat.add_mul]
    have t := Nat.mul_le_mul_left y lo
    have u := Nat.mul_le_mul_left y up
    have z : 0<(y+40)^cs.length := Nat.pow_pos (by omega)
    omega

private theorem costBound {m : Nat} (hm : 64≤m) :
    cost (m^2) ≤ m^(5*m^2) := by
  have facLe : fac (m^2) ≤ (m^2)^(m^2) := by
    rw [← prodConst (m^2) (m^2)]
    exact prodLe (f := fun i => i+1) (fun i hi => hi)
  unfold cost
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 30≤m) _)
    (Nat.mul_le_mul facLe facLe))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem interval {m i : Nat} (hm : 64≤m) (hi : i<m^2) :
    m^48 ≤ poly (point (m^6) i) coeffs ∧ poly (point (m^6) i) coeffs ≤ m^56 := by
  have mp : 0<m := by omega
  have hi' := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right mp (by decide : 2≤6))
  have big : m≤m^6 := by simpa using Nat.pow_le_pow_right mp (by decide : 1≤6)
  have h := Nat.mul_le_mul_right (m^6) hm
  have up : point (m^6) i + 40 ≤ m^7 := by
    rw [Nat.pow_succ m 6,Nat.mul_comm (m^6) m]
    unfold point
    omega
  obtain ⟨l,u⟩ := polyBounds (point (m^6) i) coeffs (by simp [coeffs])
  change _ ^ 8 ≤ _ at l
  change _ ≤ _ ^ 8 at u
  exact ⟨Nat.le_trans (Nat.pow_le_pow_left (show m^6 ≤ point (m^6) i by unfold point; omega) 8) l
    |> fun t => by rw [← Nat.pow_mul] at t; exact t,
    by have t := Nat.le_trans u (Nat.pow_le_pow_left up 8); rw [← Nat.pow_mul] at t; exact t⟩

/-- With n=m² samples, smoothness would give exponent 40n+448m,
    strictly below 48n for m ≥ 64. -/
private theorem largeFactor {m : Nat} (hm : 64≤m) :
    ∃ p, IsPrime p ∧ m<p ∧ ∃ i, i<m^2 ∧ p ∣ poly (point (m^6) i) coeffs := by
  apply Classical.byContradiction
  intro bad
  have mp : 0<m := by omega
  let f i := poly (point (m^6) i) coeffs
  have smooth (p : Nat) (hp : IsPrime p) (d : p ∣ prod f (m^2)) : p≤m := by
    obtain ⟨i,hi,di⟩ := factorProd hp d
    exact Nat.le_of_not_gt (fun h => bad ⟨p,hp,h,i,hi,di⟩)
  have lo : (m^48)^(m^2) ≤ prod f (m^2) := by
    rw [← prodConst (m^48) (m^2)]
    exact prodLe (fun i hi => (interval hm hi).1)
  have up := smoothBound (Nat.pow_pos mp) (Nat.pow_pos mp) (Nat.pow_pos mp) coeffs
    (fun i hi => (interval hm hi).2) smooth
  have all := Nat.le_trans (Nat.le_trans lo up)
    (Nat.mul_le_mul_right (((m^56)^coeffs.length)^m) (Nat.pow_le_pow_left (costBound hm) coeffs.length))
  rw [show coeffs.length=8 by rfl,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
    ← Nat.pow_mul,← Nat.pow_add] at all
  have sq : 64*m≤m^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hm
  have lt : 5*m^2*8+56*(8*m) < 48*m^2 := by omega
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by omega : 1<m) lt) all

/-- A polynomial window suffices because we vary the dimension after fixing the prime. -/
theorem prime_window {m : Nat} (hm : 64≤m) :
    ∃ n, m < 30*n+1 ∧ 30*n+1 ≤ m^56 ∧ IsPrime (30*n+1) := by
  obtain ⟨p,hp,lt,i,hi,d⟩ := largeFactor hm
  have repr (y : Nat) : poly y coeffs = cyclotomicValue y := by
    simp [poly,coeffs,cyclotomicValue]
  have eq := cyclotomic_prime hp (show p ∣ cyclotomicValue (point (m^6) i) by
    rw [← repr]; exact d) (by omega)
  have pos := polyPos (show 0<point (m^6) i by
    have : 0<m^6 := Nat.pow_pos (by omega)
    unfold point; omega) coeffs
  have le := Nat.le_trans (Nat.le_of_dvd pos d) (interval hm hi).2
  exact ⟨(p-1)/30,by rw [eq]; exact lt,by rw [eq]; exact le,by rw [eq]; exact hp⟩

theorem admissible_window {m : Nat} (hm : 64≤m) :
    ∃ p, m<p ∧ p≤m^56 ∧ DigitAsymptotic.Admissible p := by
  obtain ⟨n,h,u,prime⟩ := prime_window hm
  exact ⟨_,h,u,FinFieldInstances.admissible_of_prime prime⟩

#print axioms prime_window
#print axioms admissible_window
end PathWeaverFormal.QuantitativePrimeProgression

