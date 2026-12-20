import PathWeaverFormal.ShellPalette
import PathWeaverFormal.DigitAsymptotic

/-!
Share one inner list across all squared-step scales. Saving exact
integer projections avoids truncation at the smallest scale.
-/
namespace PathWeaverFormal.Shell
open Classical FiniteTables ShellTables DigitPalette MirrorDigitTransfer

variable {α : Type} {m n k g C B u d N s p D : Nat}

theorem combine_lists (tests : Fin s → List α) (len : ∀ z, (tests z).length≤d) :
    ∃ xs : List α, xs.length≤s*d ∧ ∀ z, tests z ⊆ xs := by
  let xs := (List.finRange s).flatMap tests
  have bound (is : List (Fin s)) : (is.flatMap tests).length≤is.length*d := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have := len i; omega
  exact ⟨xs,by simpa [xs] using bound (List.finRange s),
    fun z _ hz => List.mem_flatMap.mpr ⟨z,by simp,hz⟩⟩

def tupleCost (m n g k C d s B u : Nat) :=
  (cost m g k C d)^s*(m*(2*B+1)^n)^(g*u)

def encode (B : Nat) (x : Point n) : Fin ((2*B+1)^n) :=
  word n (fun i => ⟨(x i+B).toNat%(2*B+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem decode {x y : Point n} (hx : Inside B x) (hy : Inside B y)
    (e : encode B x=encode B y) : x=y := by
  funext i
  have eq := congrArg Fin.val (congrFun (word_inj n e) i)
  change (x i+B).toNat%(2*B+1)=(y i+B).toNat%(2*B+1) at eq
  have := hx i
  have := hy i
  rw [Nat.mod_eq_of_lt (by omega : (x i+B).toNat<2*B+1),
    Nat.mod_eq_of_lt (by omega : (y i+B).toNat<2*B+1)] at eq
  omega

theorem palette (xs : List α) (V : α → Cloud m n)
    (hm : 0<m) (hn : 0<n) (hg : 0<g) (C : Nat) (hk : 0<k)
    (dim : n≤k^2) (hd : 0<d) (size : 4*xs.length≤2^d) (room : 2*d≤2^(3*m))
    (few : 2*(s*d)≤2^u) (bounded : ∀ x ∈ xs, ∀ i, Inside B (V x i)) :
    ∃ f : α → Fin (tupleCost m n g k C d s B u),
      ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ e ∈ xs,
        (∀ i, Line (V a i) (V b i) (V c i) (V e i)) →
        (∃ z : Fin s, Dense g (Moderate C (2^z.val) (V b) (V c))) →
        f a=f e → f b≠f c := by
  have one (z : Fin s) := one_scale xs V hn hg (Nat.pow_pos (by decide : 0<2) (n := z.val))
    C hk dim hd size room bounded
  let outer (x : α) (z : Fin s) := Classical.choose (one z) x
  let tests (z : Fin s) := Classical.choose (Classical.choose_spec (one z))
  have hit (x : α) : ∃ ids : Fin (g*u) → Fin m, x ∈ xs →
      ∀ z, ∀ P ∈ tests z x, Dense g P → ∃ i, P (ids i) := by
    by_cases hx : x ∈ xs
    · obtain ⟨targets,len,sub⟩ := combine_lists (d := d) (fun z => tests z x)
        (fun z => (Classical.choose_spec (Classical.choose_spec (one z))).1 x hx)
      obtain ⟨ids,good⟩ := hitting hm hg targets (Nat.le_trans (Nat.mul_le_mul_left _ len) few)
      exact ⟨ids,fun _ z P hp => good P (sub z hp)⟩
    · exact ⟨fun _ => ⟨0,hm⟩,fun h => False.elim (hx h)⟩
  let ids x := Classical.choose (hit x)
  let remember (x : α) (j : Fin (g*u)) := join (ids x j) (encode B (V x (ids x j)))
  let f (x : α) := join (word s (outer x)) (word (g*u) (remember x))
  refine ⟨f,?_⟩
  intro a ha b hb c hc e he line active out inn
  obtain ⟨z,hz⟩ := active
  have same := congrFun (word_inj s (join_inj out).1) z
  obtain ⟨P,mem,large,diff⟩ := (Classical.choose_spec (Classical.choose_spec (one z))).2
    a ha b hb c e he line hz same
  obtain ⟨i,hi⟩ := Classical.choose_spec (hit b) hb z P mem large
  obtain ⟨eq,val⟩ := join_inj (congrFun (word_inj (g*u) (join_inj inn).2) i)
  apply diff _ hi
  rw [← eq] at val
  exact decode (bounded _ hb _) (bounded _ hc _) val

def bound (p D m n g k C d s B u : Nat) :=
  8^D*(1+D*(p-1)^2)*tupleCost m n g k C d s B u

theorem h_le (odd : p%2=1) (cap : N≤p^D) (V : Nat → Cloud m n)
    (hm : 0<m) (hn : 0<n) (hg : 0<g) (hk : 0<k) (dim : n≤k^2)
    (hd : 0<d) (size : 4*N≤2^d) (room : 2*d≤2^(3*m)) (few : 2*(s*d)≤2^u)
    (bounded : ∀ x, x<N → ∀ i, Inside B (V x i))
    (affine : ∀ a t, 0<t → a+3*t<N →
      (∀ j, j<D → digit p j a + digit p j (a+2*t) = 2*digit p j (a+t) ∧
        digit p j (a+t)+digit p j (a+3*t)=2*digit p j (a+2*t)) →
      ∀ i, Line (V a i) (V (a+t) i) (V (a+2*t) i) (V (a+3*t) i))
    (spread : ∀ x y, x<y → y<N →
      ∃ z : Fin s, Dense g (Moderate C (2^z.val) (V x) (V y))) :
    Jsp158.h N ≤ bound p D m n g k C d s B u := by
  obtain ⟨f,ok⟩ := palette (List.range N) V hm hn hg C hk dim hd
    (by rw [List.length_range];exact size) room few (fun x hx => bounded x (List.mem_range.mp hx))
  obtain ⟨paint,good⟩ := of_affine_mirror_free odd cap f
    (fun a t ht last line => ok _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega))
      _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr last) (affine a t ht last line)
      (spread _ _ (by omega) (by omega)))
  exact Jsp158.h_le_of_validOn good

#print axioms h_le
end PathWeaverFormal.Shell
