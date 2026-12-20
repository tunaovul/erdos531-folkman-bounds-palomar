module

public import Erdos531FolkmanBounds.Tower4.Retention

/-! REPORT7 §6 lines 292 and 309–313. Budget for boundary losses. -/

@[expose] public section

noncomputable section
namespace Folk

def localTol (k : ℕ) := (u k k / (1000*(k:ℝ)))^40
def allowance (k : ℕ) := u k k ^ 3 / (k:ℝ)
variable {k n i H q M Z : ℕ}

theorem localTol_pos (hk : 2 ≤ k) : 0 < localTol k := by
  have := u_pos hk k
  unfold localTol
  positivity
theorem allowance_pos (hk : 2 ≤ k) : 0 < allowance k := by
  have := u_pos hk k
  unfold allowance
  positivity

theorem localTol_small (hk : 2 ≤ k) : localTol k ≤ 1/2^20 := by
  have t : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have a : u k k/(1000*(k:ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [u_unit hk k]
  have p := u_pos hk k
  exact (pow_le_pow_left₀ (by positivity) a 40).trans (by norm_num)

theorem localTol_error (hk : 2 ≤ k) : 1000*(k:ℝ)^3*localTol k ≤ u k k ^ 3 := by
  have t : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have p := u_pos hk k
  have a : u k k/(1000*(k:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [u_unit hk k]
  have b : 1000*(k:ℝ)^3 ≤ (1000*k)^3 := by
    rw [mul_pow]
    gcongr
    norm_num
  unfold localTol
  apply (mul_le_mul b (pow_le_pow_of_le_one (by positivity) a (by decide : 3 ≤ 40))
    (by positivity) (by positivity)).trans
  rw [div_pow,mul_div_cancel₀ _ (by positivity)]

theorem error_u (hk : 2 ≤ k) (hi : i ≤ k) :
    1000*(k:ℝ)^3*localTol k ≤ u k i := by
  have b := pow_le_pow_of_le_one (u_pos hk k).le (u_unit hk k) (by decide : 1 ≤ 3)
  rw [pow_one] at b
  exact (localTol_error hk).trans (b.trans (u_anti hk hi))

theorem tol_for_flat (hk : 2 ≤ k) (hi : i ≤ k) : (2*k+1)*localTol k ≤ u k i/2 := by
  have t : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have a : 2*(2*(k:ℝ)+1) ≤ 1000*k^3 := by
    nlinarith [pow_le_pow_right₀ (show 1 ≤ (k:ℝ) by linarith) (show 1 ≤ 3 by decide)]
  linarith [mul_le_mul_of_nonneg_right a (localTol_pos hk).le,error_u hk hi]

theorem boundary_cost (hk : 2 ≤ k) (hi : i ≤ k)
    (fit : (q:ℝ)*M ≤ localTol k * ↑(8*k*H:ℕ)) (le : Z ≤ 2*k*M) :
    18*(q:ℝ)*Z ≤ u k i * H ∧ 2*(q:ℝ)*Z ≤ allowance k * H := by
  have t : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have p := localTol_pos hk
  push_cast at fit
  have b : (q:ℝ)*Z ≤ 16*(k:ℝ)^2*localTol k*H := by
    have a : (Z:ℝ) ≤ 2*k*M := by exact_mod_cast le
    linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) q),
      mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg (α := ℝ) k)]
  constructor
  · have e : 288*(k:ℝ)^2 ≤ 1000*k^3 := by
      nlinarith [pow_le_pow_right₀ (show 1 ≤ (k:ℝ) by linarith) (show 2 ≤ 3 by decide)]
    have w := (mul_le_mul_of_nonneg_right e p.le).trans (error_u hk hi)
    linarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg H)]
  rw [allowance,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right (localTol_error hk) (Nat.cast_nonneg H),
    show 0 ≤ (k:ℝ)^3*localTol k*H by positivity]
#print axioms boundary_cost
end Folk
