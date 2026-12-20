import PathWeaverFormal.CoarseEnergy

/-!
A multiscale palette. The number k of shifts and the number s of dyadic
bands are independent parameters. A label from the outer pair chooses
the shift used to compare both pairs' coarse energies.
-/
namespace PathWeaverFormal.Multiscale
open Classical FiniteTables GridSelection BlockSelector DigitPalette MirrorDigitTransfer
open ResidueBins
variable {k s m n p D R H L N : Nat}

def budget (p m n k s R H L : Nat) :=
  8^(m*n) * (1 + m*n*(p-1)^2) * (((m*n*p)^R+1) *
    (ResidueBins.cost (m*n) k R H * (CoarseEnergy.cost m n k L)^k)^s)

private theorem distinguish (hp : 0<p) (hd : 0<D) (cap : N≤p^D) (R : Nat) :
    ∃ g : Nat → Fin ((D*p)^R+1), ∀ x y, x<y → y<N → g x=g y →
      R < cnt (List.finRange D) (fun j => 1≤gap (digit p j.val x) (digit p j.val y)) := by
  let data (x : Nat) (i : Fin D) : Fin p := ⟨digit p i.val x,digitLt hp _ _⟩
  obtain ⟨g,hg⟩ := sparseWords hp hd R
  refine ⟨fun x => g (data x),?_⟩
  intro x y lt last same
  apply Nat.lt_of_not_ge
  intro small
  have eq := hg _ _ same (covered_of_count hd (Nat.le_trans (cnt_mono (by
    intro i _ h
    have ne : digit p i.val x≠digit p i.val y := fun u => h (Fin.ext u)
    unfold gap
    omega)) small))
  have full : y < p^(D*1) := by rw [Nat.mul_one]; omega
  apply Nat.ne_of_lt lt
  apply extBlocks hp (Nat.lt_trans lt full) full
  intro i
  unfold block
  apply congrArg (word 1)
  funext j
  have j0 : j.val=0 := by omega
  apply Fin.ext
  simpa [row,j0] using (show digit p i.val x=digit p i.val y from congrArg Fin.val (congrFun eq i))

theorem h_le (odd : p%2=1) (hm : 0<m) (hn : 0<n) (hk : 0<k)
    (cap : N≤p^(m*n)) (radix : p≤2^s+1) (room : m*n<k*(H+1))
    (many : s*(m+2*D)≤R)
    {T : (Fin m → Fin (CoarseEnergy.levels n k+1)) → Fin L → Fin m} (sel : Tolerant T D) :
    Jsp158.h N ≤ budget p m n k s R H L := by
  have hp : 0<p := by omega
  have hd := Nat.mul_pos hm hn
  let v (x : Nat) (j : Fin (m*n)) := digit p j.val x
  obtain ⟨g,hg⟩ := distinguish hp hd cap R
  have pos (z : Fin s) : 0<2^z.val := Nat.pow_pos (by decide)
  let bin (z : Fin s) := ResidueBins.label hd (pos z) room R
  let energy (z : Fin s) (i : Fin k) := CoarseEnergy.label hk hn (pos z) i sel
  let coarse (x : Nat) (z : Fin s) (i : Fin k) := Classical.choose (energy z i) (v x)
  let data (x : Nat) (z : Fin s) :=
    join (Classical.choose (bin z) (v x)) (word k (coarse x z))
  let aux (x : Nat) := join (g x) (word s (data x))
  suffices ∀ a q, 0<q → a+3*q<N →
      (∀ j : Fin (m*n), v a j+v (a+2*q) j=2*v (a+q) j ∧ v (a+q) j+v (a+3*q) j=2*v (a+2*q) j) →
      aux a=aux (a+3*q) → aux (a+q) ≠ aux (a+2*q) by
    obtain ⟨paint,ok⟩ := of_affine_mirror_free odd cap aux
      (fun a q h e line => this a q h e (fun j => line _ j.isLt))
    exact Jsp158.h_le_of_validOn ok
  intro a q h last line outer inner
  obtain ⟨_,o⟩ := join_inj outer
  obtain ⟨e,b⟩ := join_inj inner
  let step (j : Fin (m*n)) := gap (v (a+q) j) (v (a+2*q) j)
  have tiny (j : Fin (m*n)) : step j < 2^s := by
    have small (x : Nat) : v x j<p := digitLt hp _ _
    have := small a
    have := small (a+3*q)
    have := line j
    have := Nat.pow_pos (n := s) (by decide : 0<2)
    unfold step gap
    omega
  have active := hg (a+q) (a+2*q) (by omega) (by omega) e
  obtain ⟨z,few,mid⟩ := band step tiny many active
  obtain ⟨bins,out⟩ := join_inj (congrFun (word_inj s o) z)
  obtain ⟨_,inn⟩ := join_inj (congrFun (word_inj s b) z)
  obtain ⟨i,same⟩ := Classical.choose_spec (bin z) _ _ _ _ line few bins
  have close := Classical.choose_spec (energy z i) _ _ _ _ line same
    (congrFun (word_inj k out) i) (congrFun (word_inj k inn) i)
  unfold step at mid
  omega

#print axioms h_le
end PathWeaverFormal.Multiscale
