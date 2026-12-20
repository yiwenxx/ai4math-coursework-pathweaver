import PathWeaverFormal.DigitAsymptotic

/-!
The finite inequalities underlying the exponent formula. A cyclic template
can be repeated at no loss. The digit guard is applied once at the end.
Conversely three consecutive tagged blocks turn an interval into a cycle.
-/
namespace PathWeaverFormal.MirrorCapacity
open Jsp158

def Cycle (m r : Nat) (g : Nat → Fin r) : Prop :=
  (∀ x, g (x%m) = g x) ∧
  ∀ a s, g a = g (a+3*s) → g (a+s) = g (a+2*s) → m ∣ s

private def pack {r t : Nat} (a : Fin r) (b : Fin t) : Fin (r*t) :=
  ⟨a.val+r*b.val,calc
    _ < r*(b.val+1) := by rw [Nat.mul_succ]; have := a.isLt; omega
    _ ≤ _ := Nat.mul_le_mul_left _ b.isLt⟩

private theorem unpack {r t : Nat} {a b : Fin r} {c d : Fin t}
    (e : pack a c = pack b d) : a=b ∧ c=d := by
  have pos := Nat.zero_lt_of_lt a.isLt
  constructor
  · apply Fin.ext
    simpa [pack,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using
      congrArg (fun z => z.val % r) e
  · apply Fin.ext
    simpa [pack,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt a.isLt,Nat.div_eq_of_lt b.isLt] using
      congrArg (fun z => z.val / r) e

theorem repeat_cycle {m r : Nat} (hm : 0<m) {g : Nat → Fin r} (ok : Cycle m r g)
    (k : Nat) : ∃ f : Nat → Fin (r^k), ∀ a s,
      f a = f (a+3*s) → f (a+s) = f (a+2*s) → m^k ∣ s := by
  induction k with
  | zero => exact ⟨fun _ => ⟨0,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih
    rw [show r^(k+1)=r*r^k from Nat.pow_succ']
    refine ⟨fun x => pack (g x) (f (x/m)),?_⟩
    intro a s outer inner
    obtain ⟨o,u⟩ := unpack outer
    obtain ⟨i,v⟩ := unpack inner
    obtain ⟨d,rfl⟩ := ok.2 a s o i
    have along (j : Nat) : (a+j*(m*d))/m = a/m+j*d := by
      rw [Nat.mul_left_comm j m,Nat.add_mul_div_left _ _ hm]
    rw [along 3] at u
    rw [Nat.add_mul_div_left _ _ hm,along 2] at v
    rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (hf _ _ u v)

/-- The exponent of any finite cyclic mirror separator is an upper bound
    for the asymptotic exponent of the interval problem. -/
theorem upper {m r : Nat} (hm : 0<m) {g : Nat → Fin r} (ok : Cycle m r g)
    {N k p D : Nat} (odd : p%2=1) (cap : N≤m^k) (size : N≤p^D) :
    h N ≤ 8^D * (1+D*(p-1)^2) * r^k := by
  obtain ⟨f,hf⟩ := repeat_cycle hm ok k
  obtain ⟨paint,valid⟩ := DigitPalette.of_mirror_free odd size f (by
    intro a s pos last outer inner
    have := Nat.le_of_dvd pos (hf a s outer inner)
    omega)
  exact h_le_of_validOn valid

private theorem carry {n : Nat} (hn : 0<n) (a s : Nat) :
    ((a+s)/n = a/n + s/n ∧ (a+s)%n = a%n+s%n) ∨
    ((a+s)/n = a/n + s/n + 1 ∧ (a+s)%n+n = a%n+s%n) := by
  have eq : a+s = (a%n+s%n)+n*(a/n+s/n) := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div a n
    have := Nat.mod_add_div s n
    omega
  rw [eq,Nat.add_mul_div_left _ _ hn,Nat.add_mul_mod_self_left]
  have := Nat.mod_lt a hn
  have := Nat.mod_lt s hn
  by_cases small : a%n+s%n<n
  · left; rw [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]; omega
  · right
    have e : a%n+s%n = (a%n+s%n-n)+n := by omega
    have lt : a%n+s%n-n<n := by omega
    have div : (a%n+s%n)/n=1 := by
      rw [e,Nat.add_div_right _ hn,Nat.div_eq_of_lt lt]
    have mod := Nat.mod_add_div (a%n+s%n) n
    rw [div,Nat.mul_one] at mod
    omega

private theorem uniform {n : Nat} (hn : 0<n) (a s : Nat)
    (o : a/n%3 = (a+3*s)/n%3) (i : (a+s)/n%3 = (a+2*s)/n%3) :
    (a%n+(a+2*s)%n = (a+s)%n+(a+s)%n ∧
     (a+s)%n+(a+3*s)%n = (a+2*s)%n+(a+2*s)%n) ∧
    (a%n=(a+s)%n → 3*n ∣ s) := by
  have h₁ := carry hn a s
  have h₂ := carry hn (a+s) s
  have h₃ := carry hn (a+2*s) s
  rw [show a+s+s=a+2*s by omega] at h₂
  rw [show a+2*s+s=a+3*s by omega] at h₃
  constructor
  · omega
  · intro same
    have mod := Nat.mod_lt s hn
    have z : s%n=0 := by omega
    have q : s/n%3=0 := by omega
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero q
    refine ⟨k,?_⟩
    have e := Nat.mod_add_div s n
    rw [z,Nat.zero_add,hk] at e
    rw [← e,Nat.mul_comm 3 n,Nat.mul_assoc]


private theorem mirrorConstant {n : Nat} {g : Nat → Nat}
    (free : ∀ a s, 0<s → a+3*s<n → NotABBA (g a) (g (a+s)) (g (a+2*s)) (g (a+3*s)))
    {a b c d : Nat} (ha : a<n) (hd : d<n) (l : a+c=b+b) (r : b+d=c+c)
    (o : g a=g d) (i : g b=g c) : a=b := by
  by_cases lt : a<b
  · have h := free a (b-a) (by omega) (by omega)
    rw [show a+(b-a)=b by omega,show a+2*(b-a)=c by omega,show a+3*(b-a)=d by omega] at h
    exact False.elim ((h.resolve_left (fun ne => ne o)) i)
  by_cases gt : b<a
  · have h := free d (a-b) (by omega) (by omega)
    rw [show d+(a-b)=c by omega,show d+2*(a-b)=b by omega,show d+3*(a-b)=a by omega] at h
    exact False.elim ((h.resolve_left (fun ne => ne o.symm)) i.symm)
  omega

/-- Three block tags suffice to make an interval mirror separator cyclic. -/
theorem triple {n r : Nat} (hn : 0<n) (g : Nat → Nat) (bound : ∀ x, x<n → g x<r)
    (free : ∀ a s, 0<s → a+3*s<n → NotABBA (g a) (g (a+s)) (g (a+2*s)) (g (a+3*s))) :
    ∃ f, Cycle (3*n) (3*r) f := by
  let tag (x : Nat) : Fin 3 := ⟨x/n%3,by omega⟩
  let val (x : Nat) : Fin r := ⟨g (x%n),bound _ (Nat.mod_lt _ hn)⟩
  refine ⟨fun x => pack (tag x) (val x),?_,?_⟩
  · intro x
    have period (a k : Nat) : pack (tag (a+3*n*k)) (val (a+3*n*k)) = pack (tag a) (val a) := by
      rw [Nat.mul_comm 3 n,Nat.mul_assoc]
      have t : tag (a+n*(3*k))=tag a := by
        apply Fin.ext
        simp [tag,Nat.add_mul_div_left _ _ hn]
      have v : val (a+n*(3*k))=val a := by apply Fin.ext; simp [val]
      rw [t,v]
    exact (period (x%(3*n)) (x/(3*n))).symm.trans (by rw [Nat.mod_add_div])
  · intro a s o i
    obtain ⟨ot,ov⟩ := unpack o
    obtain ⟨it,iv⟩ := unpack i
    obtain ⟨⟨l,r'⟩,h⟩ := uniform hn a s (congrArg Fin.val ot) (congrArg Fin.val it)
    exact h (mirrorConstant free (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) l r'
      (congrArg Fin.val ov) (congrArg Fin.val iv))

theorem lower {n : Nat} (hn : 0<n) : ∃ f, Cycle (3*n) (3*h n) f := by
  obtain ⟨colors,sz,legal,bound⟩ := (h_spec n).1
  apply triple hn (getColor colors) (fun x hx => bound x (by omega))
  intro a s pos last
  have ok := legal a s pos (by omega)
  unfold AtLeastThreeColors at ok
  unfold NotABBA
  grind only

/-- No logarithms are needed for the finite, rational comparison.
    For N between m^(t²) and m^((t+1)²) the overhead is only exponential in t. -/
theorem rational_upper {m r a b t N : Nat} (hm : 2≤m) {g : Nat → Fin r}
    (ok : Cycle m r g) (rate : r^b ≤ m^a) (lo : m^(t^2) ≤ N) (hi : N ≤ m^((t+1)^2)) :
    h N ^ b ≤ N^a * m^((8*b+2*a)*(t+1)) := by
  have mp : 0<m := by omega
  let u := t+1
  let p := 2*m^u+1
  have odd : p%2=1 := by unfold p; omega
  have size : N≤p^u := calc
    _ ≤ m^(u^2) := hi
    _ = (m^u)^u := by rw [Nat.pow_two,Nat.pow_mul]
    _ ≤ p^u := Nat.pow_le_pow_left (by unfold p; omega) _
  have two : 2≤m^u := by
    apply Nat.le_trans hm
    simpa using Nat.pow_le_pow_right mp (by unfold u; omega : 1≤u)
  have line : 1+u≤m^u := by
    suffices ∀ j : Nat, 1+j≤m^j from this u
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ]
      have := Nat.mul_le_mul_left (m^j) hm
      omega
  have guard : 8^u * (1+u*(p-1)^2) ≤ m^(8*u) := by
    have tag : 8^u ≤ m^(3*u) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hm 3) _
    have digits : p-1 ≤ (m^u)^2 := by
      rw [Nat.pow_two]; unfold p
      have := Nat.mul_le_mul_right (m^u) two
      omega
    have ene : 1+u*(p-1)^2 ≤ m^(5*u) := calc
      _ ≤ (1+u)*((m^u)^2)^2 := by
        have s := Nat.mul_le_mul_left u (Nat.pow_le_pow_left digits 2)
        have z : 0<((m^u)^2)^2 := Nat.pow_pos (Nat.pow_pos (by omega))
        rw [Nat.add_mul 1 u,Nat.one_mul]
        exact Nat.add_le_add z s
      _ ≤ m^u*((m^u)^2)^2 := Nat.mul_le_mul_right _ line
      _ = m^(5*u) := by
        rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,show u+u*(2*2)=5*u by omega]
    apply Nat.le_trans (Nat.mul_le_mul tag ene)
    rw [← Nat.pow_add,show 3*u+5*u=8*u by omega]
    exact Nat.le_refl _
  have core := upper mp ok odd hi size
  have rpow : (r^(u^2))^b ≤ (m^a)^(u^2) := by
    rw [← Nat.pow_mul,Nat.mul_comm (u^2),Nat.pow_mul]
    exact Nat.pow_le_pow_left rate _
  calc
    _ ≤ (8^u * (1+u*(p-1)^2) * r^(u^2))^b := Nat.pow_le_pow_left core _
    _ ≤ (m^(8*u))^b * (m^a)^(u^2) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left guard _) rpow
    _ ≤ (m^(t^2))^a * m^((8*b+2*a)*(t+1)) := by
      rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_add]
      apply Nat.pow_le_pow_right mp
      unfold u
      have eq : 8*(t+1)*b+a*(t+1)^2+a = t^2*a+(8*b+2*a)*(t+1) := by grind only
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo _)

/-- If every cyclic template costs at least exponent a/b, the interval
    problem inherits this lower bound up to the constant three. -/
theorem rational_lower {a b n : Nat} (hn : 0<n)
    (all : ∀ m r, 1<m → ∀ g, Cycle m r g → m^a ≤ r^b) :
    (3*n)^a ≤ (3*h n)^b := by
  obtain ⟨g,hg⟩ := lower hn
  exact all _ _ (by omega) g hg

#print axioms rational_upper
#print axioms rational_lower
#print axioms upper
#print axioms triple
#print axioms lower
end PathWeaverFormal.MirrorCapacity

