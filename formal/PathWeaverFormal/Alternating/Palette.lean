import PathWeaverFormal.Alternating.Project

/-! Forward and reverse recursion with independently bounded outer and inner alphabets. -/
namespace PathWeaverFormal.Alternating
open Classical FiniteTables Shell DigitPalette Spread MirrorDigitTransfer

variable {D B d m n s u U V k a N p : Nat}

def Palette (D B d U V : Nat) : Prop :=
  ∀ ⦃β : Type⦄ (xs : List β) (X : β → Point D), 4*xs.length≤2^d →
    (∀ x ∈ xs, Inside B (X x)) → Pairing xs (aligned X) U V

theorem leaf (D B d : Nat) : Palette D B d 1 ((2*B+1)^D) :=
  fun ⦃_⦄ xs X _ h => trivial_right xs X h

theorem Palette.relax {U' V' B' : Nat} (h : Palette D B d U V)
    (b : B'≤B) (x : U≤U') (y : V≤V') : Palette D B' d U' V' :=
  fun ⦃_⦄ xs X size bound =>
    (h xs X size (fun z hz i => Nat.le_trans (bound z hz i) b)).enlarge x y

structure Step (D B d m n s u : Nat) : Prop where
  pos : 0<D
  len : m*n=16384*D
  dim : 131072≤n
  scales : n*(D*(2*B)^2)<2^s
  trials : 0<d
  room : 2*d≤2^(3*m)
  few : 2*(s*d)≤2^u

def forwardMain (m k d s : Nat) := (cost m concentration k spreadFactor d)^s
def reverseMain (m n a d s : Nat) := (reverseCost m n concentration a spreadFactor d s)^s
def selected (m u V : Nat) := (m*V)^(concentration*u)

theorem forward (h : Step D B d m n s u) (hk : 0<k) (size : n≤k^2)
    (next : Palette n (D*B) d U V) :
    Palette D B d (forwardMain m k d s*U^m) (selected m u V) := by
  intro β xs X cap hx
  have := h.pos
  have := h.len
  have hm := Nat.pos_of_mul_pos_right (show 0<m*n by omega)
  have hn := Nat.pos_of_mul_pos_left (show 0<m*n by omega)
  have hg : 0<concentration := by decide
  obtain ⟨W,bound,active⟩ := project_all xs X h.pos h.dim h.len h.scales hx
  refine merge xs _ (signal W) (fun i => aligned (fun x => W x i)) hm hg h.few
    (fun i => next _ _ cap (fun x mem => bound x mem i)) active ?_
  intro j
  obtain ⟨f,T,small,ok⟩ := one_scale xs W hn hg (weight_pos j.val)
    spreadFactor hk size h.trials cap h.room bound
  refine ⟨f,T,small,?_⟩
  intro x dx y dy z _ l dl line same
  obtain ⟨P,mem,big,diff⟩ := ok x dx y dy z l dl line.1 line.2 same
  exact ⟨P,mem,big,fun i t => ⟨line.1 i,diff i t⟩⟩

theorem backward (h : Step D B d m n s u) (size : n≤2^(3*a))
    (next : Palette n (D*B) d U V) :
    Palette D B d (selected m u U) (reverseMain m n a d s*V^m) := by
  intro β xs X cap hx
  have := h.pos
  have := h.len
  have hm := Nat.pos_of_mul_pos_right (show 0<m*n by omega)
  have hn := Nat.pos_of_mul_pos_left (show 0<m*n by omega)
  have hg : 0<concentration := by decide
  obtain ⟨W,bound,active⟩ := project_all xs X h.pos h.dim h.len h.scales hx
  apply (Pairing.swap_iff _).mp
  refine merge xs _ (fun j => swap (signal W j)) (fun i => swap (aligned (fun x => W x i)))
    hm hg h.few (fun i => (Pairing.swap_iff _).mpr
      (next _ _ cap (fun x mem => bound x mem i))) ?_ ?_
  · exact fun b hb x hx l hl c hc => active x hx b hb c hc l hl
  intro j
  obtain ⟨f,T,small,ok⟩ := reverse_scale xs W hn hg j.isLt spreadFactor size h.trials cap h.room bound
  refine ⟨f,T,small,?_⟩
  intro y dy x dx l _ z dz line same
  obtain ⟨P,mem,big,diff⟩ := ok x dx y dy z dz l line.1 line.2 same
  exact ⟨P,mem,big,fun i t => ⟨line.1 i,diff i t⟩⟩

theorem Palette.h_le (h : Palette D p d U V) (odd : p%2=1)
    (cap : N≤p^D) (size : 4*N≤2^d) :
    Jsp158.h N≤8^D*(1+D*(p-1)^2)*(U*V) := by
  have hp : 0<p := by omega
  obtain ⟨F,G,ok⟩ := h (List.range N) (digits p D)
    (by rw [List.length_range];exact size) (fun x _ i => by
      have := BlockSelector.digitLt hp i.val x
      unfold digits;omega)
  let f (x : Nat) := join (F x) (G x)
  have good (x t) (ht : 0<t) (last : x+3*t<N)
      (line : ∀ j, j<D → digit p j x + digit p j (x+2*t) = 2*digit p j (x+t) ∧
        digit p j (x+t)+digit p j (x+3*t)=2*digit p j (x+2*t)) :
      f x=f (x+3*t) → f (x+t)≠f (x+2*t) := by
    intro out inn
    have rel : aligned (digits p D) x (x+t) (x+2*t) (x+3*t) := by
      refine ⟨fun j => ?_,?_⟩
      · have := line j.val j.isLt;unfold digits;omega
      · intro eq
        have pos := Spread.nonzero (D:=D) (x:=x+t) (y:=x+2*t) hp (by omega) (by omega)
        rw [eq] at pos
        exact Nat.lt_irrefl _ ((show norm (UniformProjection.diff (digits p D (x+2*t))
          (digits p D (x+2*t)))=0 from LatticeNet.dist_same _) ▸ pos)
    exact ok x (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega))
      _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr last)
      rel (join_inj out).1 (join_inj inn).2
  obtain ⟨paint,valid⟩ := of_affine_mirror_free odd cap f good
  exact Jsp158.h_le_of_validOn valid

end PathWeaverFormal.Alternating
