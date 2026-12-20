import PathWeaverFormal.Ranked.Padding

/-!
Two lists need to miss the same difference. A fixed lower answer is
absorbed first. The random part of the upper complement is chosen
before the upper answer is known.
-/
namespace PathWeaverFormal.Ranked
open Classical Shell FiniteTables Empirical Sift SignMoments
variable {α β : Type} {n s r i j k l t d W K : Nat}

variable {A F : List (Row n)} {C V : List (Fin n)} {x : Row n} {q L : Nat}

noncomputable def required (C V : List (Fin n)) (x : Row n) :=
  pick (ind n) (fun a => (a∈C ∨ a∈V) ∧ x a=false)

theorem required_in {a : Fin n} :
    a∈required C V x ↔ (a∈C ∨ a∈V) ∧ x a=false := by
  simp [required,picked,ind]

theorem required_sub (C V : List (Fin n)) (x : Row n) :
    required C V x ⊆ C++V := fun _ h => List.mem_append.mpr (required_in.mp h).1

theorem required_nd (C V : List (Fin n)) (x : Row n) :
    (required C V x).Nodup := nodup_pick _ (List.nodup_finRange _)

noncomputable def impose (F : List (Row n)) (V : List (Fin n)) (x : Row n)
    (Q : List (Fin n)) :=
  pick F (fun y => agrees V x y ∧ ∀ a∈Q, y a=true)

theorem assume_answers (p : Patch A F C x) (bulk : 2^n≤2^d*A.length)
    (base : A.length≤2^C.length*F.length) (many : thick F C x q)
    (cost : d+C.length+(q+1)≤4*s) (Q : List (Fin n))
    (sep : separate Q (required C V x)) (sz : V.length+Q.length+t≤q) :
    stable (impose F V x Q) (Q++(C++V)) s t := by
  intro u l away
  let y : Row n := fun a => if a∈u then false else if a∈Q then true else x a
  have fix (a : Fin n) (h : a∈C ∨ a∈V) : x a=y a := by
    have no : a∉u := fun z => away a z (List.mem_append_right _ (List.mem_append.mpr h))
    by_cases q' : a∈Q
    · have f := sep a q'
      have e : x a=true := by cases u : x a <;> grind [required_in]
      simp [y,no,q',e]
    · simp [y,no,q']
  let w := V++Q++u
  have bound : w.length≤q := by unfold w;rw [List.length_append,List.length_append];omega
  have a := many w bound y (fun i hi => fix i (Or.inl hi))
  have aux : cnt F (agrees w y) ≤ (zeros (impose F V x Q) u).length := by
    apply List.Nodup.length_le_of_subset (nodup_pick _ p.nd)
    intro z h
    obtain ⟨mem,m⟩ := picked.mp h
    have a (i) (p : i∈V ∨ i∈Q ∨ i∈u) : y i=z i :=
      m i (by simp [w];grind)
    have on (i) (p : i∈Q) : z i=true := by
      have no : i∉u := fun j => away i j (List.mem_append_left _ p)
      rw [←a i (by grind)]
      simp [y,no,p]
    have off' : off z u := by
      intro i hi
      rw [←a i (by grind)]
      simp [y,hi]
    exact zeros_in.mpr ⟨picked.mpr ⟨mem,fun i hi =>
      (fix i (Or.inr hi)).trans (a i (by grind)),on⟩,off'⟩
  apply Nat.le_trans bulk
  apply Nat.le_trans (Nat.mul_le_mul_left _ base)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) cost) aux

def includes (b : List (Fin n)) (z : Row n) (w : List (Fin n)) :=
  ∀ a∈w, a∈b ∨ z a=true

theorem bridge {H : Nat}
    (pool : List (List (Fin n))) (v : V.length≤L) (right : ∀ Q∈pool, Q.length≤L)
    (pn : 0<n) (pw : 0<W) (pk : 0<K) (sl : 2*s≤W)
    (rate : H^2 * (4*s) * 16 ≤ n) (enough : 2*(2*W*K)*W^2 ≤ H)
    (short : 8*s*s ≤ n) (num : 4*pool.length ≤ K^t)
    (nd : A.Nodup) (density : 2^n ≤ 2^d*A.length)
    (budget : ((2^(q+1)+1)*(d+1))*q + L≤s) (dim : 2*L+t≤q)
    (cost : d+s+(q+1)≤4*s) :
    ∃ b : List (Fin n), b.Nodup ∧ b.length=s ∧ ∀ Q∈pool, separate Q b →
      ∃ z ∈ A, off z b ∧ includes b z V ∧ ∀ i∈Q, z i=true := by
  obtain ⟨F,C,x,p,small,many,base⟩ :=
    regularize nd density (q:=q) (s:=s-L) (by omega)
  let b := required C V x
  have nd' : b.Nodup := required_nd ..
  have sub : b ⊆ C++V := required_sub ..
  have l := List.Nodup.length_le_of_subset nd' sub
  rw [List.length_append] at l
  let U := C++V
  have len : U.length≤s := by unfold U;rw [List.length_append];omega
  let m := s-b.length
  have bound : m≤s := Nat.sub_le ..
  have c : 4*m*(m+U.length) ≤ n := by
    apply Nat.le_trans _ short
    have a := Nat.mul_le_mul (Nat.mul_le_mul_left 4 bound)
      (by omega : m+U.length≤2*s)
    exact Nat.le_trans a (Nat.le_of_eq (by rw [show 8=4*2 by decide];ac_rfl))
  obtain ⟨w,hw,wd,away,ok⟩ := fill (F:=impose F V x) (Q:=fun Q => Q++U)
    U pool (fun Q => separate Q b) pn pw pk bound sl rate enough c num
    (fun _ => nodup_pick _ p.nd)
    (fun Q h sep => assume_answers p density base many (by omega) Q sep (by
      have := right Q h;omega))
  have dis : (b++w).Nodup :=
    List.nodup_append.mpr ⟨nd',wd,fun i hi j hj e => away j hj (e ▸ sub hi)⟩
  refine ⟨b++w,dis,by rw [List.length_append,(word_mem.mp hw).1];unfold m;omega,?_⟩
  intro Q h sep
  obtain ⟨z,hz,offw⟩ := ok Q h (fun a ha h => sep a ha (List.mem_append_left _ h)) (by
    intro i hi e
    rcases List.mem_append.mp e with hq|hu
    · exact sep i hq (List.mem_append_right _ hi)
    · exact away _ hi hu)
  obtain ⟨inF,matchV,onQ⟩ := picked.mp hz
  refine ⟨z,p.sub inF,?_,?_,onQ⟩
  · intro i hi
    rcases List.mem_append.mp hi with hb|hi
    · obtain ⟨hc|hv,h0⟩ := required_in.mp hb
      · exact (p.fixed z inF i hc).symm.trans h0
      · exact (matchV i hv).symm.trans h0
    · exact offw i hi
  · intro i hi
    by_cases hx : x i=false
    · exact Or.inl (List.mem_append_left _ (required_in.mpr ⟨Or.inr hi,hx⟩))
    · exact Or.inr ((matchV i hi).symm.trans (by cases e : x i <;> grind))

end PathWeaverFormal.Ranked
