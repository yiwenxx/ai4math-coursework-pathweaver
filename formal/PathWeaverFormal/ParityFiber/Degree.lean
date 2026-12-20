import PathWeaverFormal.ParityFiber.Masks

/-!
The shifted convolution of two lists annihilating monomials of
degrees below r and s has degree at most n-r-s. This is valid
also when r+s>n, in which case all the coefficients vanish.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

def Kills (S : List (Row n)) (r : Nat) :=
  ∀ a : Row n, weight a < r → parity S (mask a)=false

theorem dropCoord {S : List (Row (n+1))} (h : Kills S r) :
    Kills (S.map rest) r := by
  intro a ha
  have q := h (push false a) (by simpa [push_weight] using ha)
  rw [par_map]
  exact (par_congr (g:=mask (push false a)) (by intro x _; rw [mask_head];simp)).trans q

def ones (S : List (Row (n+1))) := (pick S (fun x => x 0=true)).map rest

theorem atOne {S : List (Row (n+1))} (h : Kills S r) : Kills (ones S) (r-1) := by
  intro a ha
  have q := h (push true a) (by rw [push_weight];simp;omega)
  unfold ones
  rw [par_map,par_pick]
  exact (par_congr (g:=mask (push true a)) (by intro x _; rw [mask_head];simp)).trans q

def coeffAt (x : Row n) (S T : List (Row n)) (b : Row n) :=
  parity S (fun u => parity T (fun v => mask (plus x (plus u v)) b))

theorem step (x u v b : Row (n+1)) :
    mask (plus x (plus u v)) b=
      let m := mask (plus (rest x) (plus (rest u) (rest v))) (rest b)
      ((!(x 0) || b 0) && m) ^^
      ((!b 0) && ((u 0 && m) ^^ (v 0 && m))) := by
  rw [mask_head]
  have eq (a b c d e : Bool) :
      ((! (a ^^ (b ^^ c)) || d) && e)=
      (((!a || d) && e) ^^ ((!d) && ((b && e) ^^ (c && e)))) := by
    revert a b c d e;decide
  exact eq _ _ _ _ _

theorem recurrence (x : Row (n+1)) (S T : List (Row (n+1))) (b : Row (n+1)) :
    coeffAt x S T b=
      (((!(x 0) || b 0) && coeffAt (rest x) (S.map rest) (T.map rest) (rest b)) ^^
        ((!b 0) && (coeffAt (rest x) (ones S) (T.map rest) (rest b) ^^
          coeffAt (rest x) (S.map rest) (ones T) (rest b)))) := by
  unfold coeffAt ones
  conv => lhs; arg 2; ext u; arg 2; ext v;rw [step]
  simp [par_map,par_pick,par_add,par_mul]

theorem kills_empty {S : List (Row 0)} (h : Kills S r) (p : 0<r) :
    parity S (fun _ => true)=false := by
  have q := h (fun _ => true) (by have g := weight_le (n:=0) (fun _ => true);omega)
  exact (par_congr (g:=mask (fun _ => true)) (by intro u _;simp [mask])).trans q

theorem degree (x : Row n) (S T : List (Row n)) (b : Row n)
    (hs : Kills S r) (ht : Kills T s) (bound : n < r+s+weight b) :
    coeffAt x S T b=false := by
  induction n generalizing r s with
  | zero =>
    have wb := weight_le b
    unfold coeffAt
    simp only [mask,Fin.forall_fin_zero,decide_true]
    by_cases hp : 0<s
    · simp only [kills_empty ht hp,par_zero]
    generalize parity T _ = v
    cases v
    · exact par_zero _
    · exact kills_empty hs (by omega)
  | succ n ih =>
    rw [weight_head] at bound
    rw [recurrence,ih _ _ _ _ (dropCoord hs) (dropCoord ht)
      (by split at bound <;> omega)]
    by_cases one : b 0=true
    · simp [one]
    simp [one] at bound
    rw [ih _ _ _ _ (atOne hs) (dropCoord ht) (by omega),
      ih _ _ _ _ (dropCoord hs) (atOne ht) (by omega)]
    simp

end
end PathWeaverFormal.ParityFiber
