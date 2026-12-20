module

public import Erdos531FolkmanBounds.Tower4.Nested

/-! REPORT7 §7 lines 342–348. Preparing a successful lower system
for the independent perturbations. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def invEps (k : ℕ) := invU k k ^ 100
def lowerLen (k L : ℕ) := L/(4*invEps k)
def perturbLen (k K : ℕ) := K/invEps k

variable {k m : ℕ} {R : Fin m → Prog}

theorem invEps_pos (hk : 2 ≤ k) : 0 < invEps k := pow_pos (invU_pos hk _) _
theorem lower_fit (k L : ℕ) : 4*invEps k*lowerLen k L ≤ L := Nat.mul_div_le _ _
theorem lower_twice (hk : 2 ≤ k) (L : ℕ) : 2*lowerLen k L ≤ L :=
  (Nat.mul_le_mul_right _ (by have := invEps_pos hk; omega : 2 ≤ 4*invEps k)).trans
    (lower_fit k L)
theorem perturb_fit (k K : ℕ) : invEps k * perturbLen k K ≤ K := Nat.mul_div_le _ _

theorem scaled_vol (P : Prog) (T : Prog)
    (inside : T.inside (lowerLen k P.len)) (long : 2 ≤ T.len) :
    invEps k * (T.scale P.step P.hd).vol ≤ P.vol := by
  have u := T.vol_bound inside long
  have e := lower_fit k P.len
  rw [Prog.scale_vol,mul_left_comm]
  change P.step * (invEps k * T.vol) ≤ P.step * P.len
  apply Nat.mul_le_mul_left
  have b := Nat.zero_le (invEps k*lowerLen k P.len)
  linarith [Nat.mul_le_mul_left (invEps k) u]

theorem scaled_value (hk : 2 ≤ k) (P T : Prog)
    (inside : T.inside (lowerLen k P.len)) (x : ℕ) (hx : x < T.len) :
    P.step ∣ (T.scale P.step P.hd).atIndex x ∧
      (↑((T.scale P.step P.hd).atIndex x):ℝ) ≤ epsilon k*P.vol := by
  rw [Prog.scale_at,eps_iff hk,mul_left_comm (invU k k^100),Prog.vol]
  refine ⟨dvd_mul_right _ _,Nat.mul_le_mul_left _ ?_⟩
  change invEps k*T.atIndex x ≤ P.len
  apply (Nat.mul_le_mul_left _ (inside x hx)).trans
  linarith [lower_fit k P.len,show 0 ≤ invEps k*lowerLen k P.len by omega]

theorem eps_k (hk : 2 ≤ k) : 2*k*epsilon k ≤ 1 := by
  have p := epsilon_pos hk
  linarith [eps_scale hk,pow_le_one₀ (u_pos hk k).le (u_unit hk _) (n := 3),
    show 0 ≤ (k:ℝ)*epsilon k by positivity]


theorem new_layout (hk : 2 ≤ k) (mk : m+1 ≤ k) (P : Prog)
    (inside : ∀ i, (R i).inside (lowerLen k P.len)) (long : ∀ i, 2 ≤ (R i).len)
    (chain : Nested k R) (j : Fin m) (first : ∀ i, j ≤ i)
    (hh : 2^bigB k ≤ perturbLen k (R j).len) :
    let A := grow R P.hd
    let D := (A j).step
    let h := perturbLen k (R j).len
    Nested k (stack A P) ∧ Layout k D h A P := by
  intro A D h
  have adj : Nested k A := chain.growing P.hd
  have div (i) : P.step ∣ (A i).step := dvd_mul_right _ _
  have vol (i) : invU k k ^ 100 * (A i).vol ≤ P.vol :=
    scaled_vol P (R i) (inside i) (long i)
  have ep := (epsilon_pos hk).le
  have head : ((A j).vol:ℝ) ≤ epsilon k*P.vol := (eps_iff hk).mpr (vol j)
  have small : (D:ℝ)*h ≤ epsilon k*(A j).vol := by
    rw [← Nat.cast_mul,eps_iff hk,mul_left_comm]
    exact Nat.mul_le_mul_left D (perturb_fit k (R j).len)
  refine ⟨adj.append div vol,hk,mk,hh,(A j).hd,div j,?_,?_,?_,?_⟩
  · calc
      _ = 2*k*((D:ℝ)*h) := by ring
      _ ≤ 2*k*(epsilon k*(A j).vol) := mul_le_mul_of_nonneg_left small (by positivity)
      _ ≤ ((A j).vol:ℝ) := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) (eps_k hk)
      _ ≤ _ := head
  · intro i
    cases i using Fin.lastCases with
    | last => rw [stack_last]; exact div j
    | cast i => rw [stack_cast]; exact (adj.ordered hk j i (first i)).1
  · intro i
    apply small.trans
    apply mul_le_mul_of_nonneg_left _ ep
    cases i using Fin.lastCases with
    | last => rw [stack_last]; exact head.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (eps_unit hk))
    | cast i => rw [stack_cast]; exact Nat.cast_le.mpr (adj.ordered hk j i (first i)).2
  · exact fun i => scaled_value hk P (R i) (inside i)

#print axioms new_layout
end Folk
