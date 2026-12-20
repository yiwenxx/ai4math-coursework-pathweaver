import PathWeaverFormal.ParityFiber.Size

/-!
Thin the low bits by a Hamming code. This permits some of the
order-four coordinates to have carries.
-/
namespace PathWeaverFormal.ParityFiber
open Classical Shell FiniteTables Empirical Sift SignMoments Ranked
noncomputable section
variable {α β γ : Type} {n m s r t k : Nat}

theorem net (xs : List (Row n)) (r : Nat) :
    ∃ L : List (Row n), L.Nodup ∧
      (∀ x∈L, ∀ y∈L, weight (plus x y)≤r → x=y) ∧
      ∀ x∈xs, ∃ y∈L, weight (plus y x)≤r := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨L,hL,sep,cov⟩ := ih
    by_cases z : ∃ y∈L, weight (plus y x)≤r
    · refine ⟨L,hL,sep,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact z
      · exact cov u hu
    have self : weight (plus x x)≤r := by simp [weight,plus,cnt_const]
    refine ⟨x::L,List.nodup_cons.mpr ⟨fun h => z ⟨x,h,self⟩,hL⟩,?_,?_⟩
    · intro u hu v hv d
      rcases List.mem_cons.mp hu with rfl|huL
      · rcases List.mem_cons.mp hv with rfl|hv
        · rfl
        · have e : plus u v=plus v u := funext (fun _ => Bool.xor_comm _ _)
          exact False.elim (z ⟨v,hv,e ▸ d⟩)
      rcases List.mem_cons.mp hv with rfl|hv
      · exact False.elim (z ⟨u,huL,d⟩)
      exact sep u huL v hv d
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨u,List.mem_cons_self,self⟩
      obtain ⟨v,hv,w⟩ := cov u hu
      exact ⟨v,List.mem_cons_of_mem _ hv,w⟩

theorem code (n r : Nat) :
    ∃ L : List (Row n), L.Nodup ∧
      (∀ x∈L, ∀ y∈L, weight (plus x y)≤r → x=y) ∧
      2^n ≤ L.length*(ball n (r+1)).length := by
  obtain ⟨L,nd,sep,cov⟩ := net (signs n) r
  refine ⟨L,nd,sep,?_⟩
  rw [← sign_len,← grid_length,
    ← List.length_map (f:=fun z : Row n × Row n => plus z.1 z.2)]
  apply (distinct n).length_le_of_subset
  intro u hu
  obtain ⟨v,hv,d⟩ := cov _ hu
  exact List.mem_map.mpr ⟨(v,plus v u),
    grid_mem.mpr ⟨hv,ball_mem.mpr (Nat.lt_succ_of_le d)⟩,plus_right v u⟩

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

theorem small_radius (n : Nat) :
    (ball n (n/968+1)).length^968 ≤ (2^12)^n := by
  have h : 968^968≤2^12*(1^1*967^967) := by decide
  have q := Nat.le_trans (count_power (a:=1) (c:=967) n (by decide) (by decide))
    (Nat.pow_le_pow_left h n)
  rw [Nat.mul_pow (2^12),Nat.one_mul n] at q
  exact Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))

theorem small_twice (n : Nat) : ((ball n (hi n)).length^2)^968 ≤ (2^953)^n := by
  have h : (121^121)^16≤2^953*(13^13*108^108)^16 := by decide
  have q := Nat.pow_le_pow_left (count_power (a:=13) (c:=108) n (by decide) (by decide)) 16
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
    Nat.mul_comm (13+108),Nat.mul_comm n,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul] at q
  have g := Nat.le_trans (by rw [← Nat.pow_mul,show 2*968=16*121 by decide,Nat.pow_mul];exact q :
      ((ball n (hi n)).length^2)^968 * ((13^13*108^108)^16)^n≤((121^121)^16)^n)
      (Nat.pow_le_pow_left h n)
  rw [Nat.mul_pow (2^953)] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

end
end PathWeaverFormal.ParityFiber
