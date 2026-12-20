import PathWeaverFormal.ParityFiber.Degree

/-!
A row for every large section. The row is supported on its
difference set and equals one on the diagonal.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

def ball (n r : Nat) := pick (signs n) (fun a => weight a < r)

theorem ball_mem {a : Row n} : a ∈ ball n r ↔ weight a < r := by
  rw [ball,picked,and_iff_right (all_rows _)]

def hits (x y : Row n) (S T : List (Row n)) :=
  parity S (fun u => parity T (fun v => decide (y=plus x (plus u v))))

theorem supported {x y : Row n} {S T : List (Row n)} (h : hits x y S T=true) :
    ∃ u∈S, ∃ v∈T, plus u v=plus x y := by
  apply Classical.byContradiction
  intro no
  have z : hits x y S T=false := by
    apply par_false
    intro u hu;apply par_false
    intro v hv;apply decide_eq_false
    intro e;apply no
    exact ⟨u,hu,v,hv,by rw [e,plus_right]⟩
  simp [z] at h

theorem on_diag (x z : Row n) (S T : List (Row n))
    (apart : ∀ u∈S, u∉z::T) (skip : z∉T) : hits x x (z::S) (z::T)=true := by
  have eq (u v : Row n) : x=plus x (plus u v) ↔ u=v := by
    constructor
    · intro h
      apply plus_cancel (x:=u)
      apply plus_cancel (x:=x)
      have j : plus x (plus u u)=x := by funext i;simp [plus]
      exact j.trans h
    · rintro rfl;funext i;simp [plus]
  have none (U : List (Row n)) (a : Row n) (h : a∉U) :
      parity U (fun v => decide (x=plus x (plus a v)))=false :=
    par_false (fun v hv => decide_eq_false (fun e => h ((eq a v).mp e ▸ hv)))
  unfold hits
  rw [par_cons,par_false (fun a ha => none _ a (apart a ha)),par_cons,none _ z skip,
    decide_eq_true ((eq z z).mpr rfl)]
  rfl

theorem represent (x y : Row n) (S T : List (Row n))
    (a : Kills S r) (b : Kills T r) (bd : n < r+r+s) :
    parity (ball n s) (fun t => mask t y && coeffAt x S T t) = hits x y S T := by
  rw [ball,par_trim _ _ _ (by
    intro t _ hn
    rw [degree x S T t a b (by omega),Bool.and_false])]
  unfold coeffAt
  simp only [← par_mul]
  rw [par_swap]
  apply par_congr
  intro u _
  rw [par_swap]
  exact par_congr (fun v _ => interval _ _)

def Difference (A : List (Row n)) (d : Row n) := ∃ u∈A, ∃ v∈A, plus u v=d

theorem section_row (x : Row n) (A : List (Row n)) (nd : A.Nodup)
    (size : 2*(ball n r).length<A.length) (bd : n<r+r+s) :
    ∃ F : Row n → Bool, ∀ y : Row n,
      let p := parity (ball n s) (fun t => mask t y && F t)
      (x=y → p=true) ∧ (p=true → Difference A (plus x y)) := by
  obtain ⟨w⟩ := relations A (ball n r) (fun u t => mask t u) nd size
  let S := w.x::w.S
  let T := w.x::w.T
  refine ⟨coeffAt x S T,?_⟩
  intro y
  have l : Kills S r := fun t h => w.lowS t (ball_mem.mpr h)
  have k : Kills T r := fun t h => w.lowT t (ball_mem.mpr h)
  dsimp only
  rw [represent x y S T l k bd]
  constructor
  · rintro rfl;exact on_diag _ _ _ _ w.apart w.skip
  · intro p
    obtain ⟨u,hu,v,hv,e⟩ := supported p
    exact ⟨u,w.left hu,v,w.right hv,e⟩

theorem section_bound (xs : List (Row n)) (nd : xs.Nodup)
    (A : Row n → List (Row n)) (uniq : ∀ x∈xs, (A x).Nodup)
    (size : ∀ x∈xs, 2*(ball n r).length<(A x).length) (bd : n<r+r+s)
    (free : ∀ x∈xs, ∀ y∈xs, Difference (A x) (plus x y) →
      Difference (A y) (plus x y) → x=y) :
    xs.length≤(ball n s).length^2 := by
  let aux := fun x hx => section_row x (A x) (uniq x hx) (size x hx) bd
  let c (x : Row n) := if hx : x∈xs then Classical.choose (aux x hx) else fun _ => false
  let F (x : Row n) (z : Row n × Row n) := c x z.1 && mask z.2 x
  let G (y : Row n) (z : Row n × Row n) := mask z.1 y && c y z.2
  rw [Nat.pow_two,← grid_length]
  apply diagonal _ _ F G nd
  intro x hx y hy
  have a := Classical.choose_spec (aux x hx) y
  have b := Classical.choose_spec (aux y hy) x
  have flip : plus y x=plus x y := funext (fun _ => Bool.xor_comm _ _)
  rw [flip] at b
  have dot : parity (grid (ball n s) (ball n s)) (fun z => F x z && G y z)=
      (parity (ball n s) (fun t => mask t y && c x t) &&
        parity (ball n s) (fun t => mask t x && c y t)) := by
    rw [← par_dot]
    apply par_congr
    intro z _;unfold F G;ac_rfl
  rw [dot]
  simp only [c,dite_eq_left hx,dite_eq_left hy]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨p,q⟩ => free x hx y hy (a.2 p) (b.2 q),fun e => ⟨a.1 e,b.1 e.symm⟩⟩

end
end PathWeaverFormal.ParityFiber
