module

public import Erdos531FolkmanBounds.Tower4.Paste

/-! REPORT7 §6 lines 279–284, 309. Recursion parameters and accumulated bias. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k i j n : ℕ}

theorem invU_pos (hk : 2 ≤ k) (i : ℕ) : 0 < invU k i := by
  induction i with
  | zero => rw [invU]; positivity
  | succ i ih => rw [invU]; positivity

theorem u_pos (hk : 2 ≤ k) (i : ℕ) : 0 < u k i := by
  have := invU_pos hk i
  unfold u
  positivity
theorem u_unit (hk : 2 ≤ k) (i : ℕ) : u k i ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ invU k i from invU_pos hk i))

def factor (k : ℕ) := (100*(k:ℝ))^(10*k)
theorem u_step (k i : ℕ) : u k (i+1) = u k i ^ 2 / factor k := by
  simp only [u,invU,factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_inv,inv_pow,div_eq_mul_inv]

theorem factor_large (hk : 2 ≤ k) : 36 ≤ factor k := by
  have t : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  exact (by linarith : 36 ≤ 100*(k:ℝ)).trans
    ((pow_one _).symm.le.trans (pow_le_pow_right₀ (by linarith) (by omega)))

theorem u_decreases (hk : 2 ≤ k) (i : ℕ) : 6*u k (i+1) ≤ u k i ^ 2 := by
  have f := factor_large hk
  rw [u_step,← mul_div_assoc,div_le_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_right (by linarith : 6 ≤ factor k) (sq_nonneg _)).trans_eq
    (mul_comm _ _)

theorem u_anti (hk : 2 ≤ k) : Antitone (u k) := by
  apply antitone_nat_of_succ_le
  intro i
  nlinarith [u_pos hk i,u_unit hk i,u_decreases hk i]

def retained (k i : ℕ) := u k k / u k i

theorem retained_pos (hk : 2 ≤ k) (i : ℕ) : 0 < retained k i :=
  div_pos (u_pos hk _) (u_pos hk _)

theorem retained_step (hk : 2 ≤ k) (i : ℕ) :
    retained k i ≤ u k i / 6 * retained k (i+1) := by
  have a := u_pos hk i
  have b := u_pos hk (i+1)
  unfold retained
  field_simp
  linarith [mul_le_mul_of_nonneg_left (u_decreases hk i) (u_pos hk k).le]

theorem retained_last (hk : 2 ≤ k) (ik : i+2 ≤ k) :
    retained k (i+1) ≤ u k i / 6 := by
  have a := u_pos hk (i+1)
  rw [retained,div_le_iff₀ a]
  have b := u_anti hk (show i ≤ i+1 by omega)
  linarith [u_anti hk ik,u_decreases hk (i+1),mul_le_mul_of_nonneg_right b a.le]

theorem factor_covers (hk : 2 ≤ k) (nk : n ≤ k) :
    6*(16*(k:ℝ)^2)^(2*n) ≤ factor k := by
  have a : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have b : 16*(k:ℝ)^2 ≤ (100*(k:ℝ))^2 := by nlinarith
  unfold factor
  apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ 100*(k:ℝ))
    (by omega : 2*(2*n)+1 ≤ 10*k))
  rw [pow_succ' (100*(k:ℝ)) (2*(2*n)),pow_mul (100*(k:ℝ)) 2 (2*n)]
  exact mul_le_mul (by linarith : 6 ≤ 100*(k:ℝ)) (pow_le_pow_left₀ (by positivity) b (2*n))
    (by positivity) (by positivity)

theorem u_transfer (hk : 2 ≤ k) (nk : n ≤ k) {x : ℝ}
    (a : u k i/6 ≤ (16*(k:ℝ)^2)^(2*n)*x) : u k (i+1) ≤ x := by
  have f := factor_large hk
  have p := u_pos hk i
  have xp : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith :
    0 ≤ (16*(k:ℝ)^2)^(2*n)*x) (by positivity)
  rw [u_step,div_le_iff₀ (by linarith)]
  have b := mul_le_mul_of_nonneg_right (factor_covers hk nk) xp
  nlinarith [u_unit hk i]
#print axioms retained_step
#print axioms u_transfer
end Folk
