module

public import Erdos531FolkmanBounds.Tower4.PeakBounds

/-! REPORT7 §7 (10), lines 359–365. Numerical room for the
Cauchy–Schwarz error, the boundary and the density increment. -/

@[expose] public section

noncomputable section
namespace Folk

def increment (k : ℕ) := u k k ^ 10
def epsilon (k : ℕ) := u k k ^ 100
def prob (k m : ℕ) := (invP k m : ℝ)⁻¹
def csError (k : ℕ) := (normCost k:ℝ) * (smallInv k:ℝ)⁻¹

variable {k m : ℕ}

theorem increment_pos (hk : 2 ≤ k) : 0 < increment k := pow_pos (u_pos hk _) _
theorem epsilon_pos (hk : 2 ≤ k) : 0 < epsilon k := pow_pos (u_pos hk _) _
theorem prob_pos (hk : 2 ≤ k) (m : ℕ) : 0 < prob k m := by
  have := invP_pos hk m
  unfold prob
  positivity
theorem normCost_pos (hk : 2 ≤ k) : 0 < normCost k := by unfold normCost; positivity
theorem smallInv_pos (k : ℕ) : 0 < smallInv k := by unfold smallInv; positivity

theorem u_small (hk : 2 ≤ k) : 100*k*u k k ≤ 1 := by
  have b : 100*k ≤ invU k 0 := by
    rw [invU]
    have a : 6*k ≤ 2^(10*k) := (by omega : 6*k ≤ 10*k).trans Nat.lt_two_pow_self.le
    exact (by omega : 100*k ≤ 1000*k).trans ((thousand_k hk).trans
      (Nat.pow_le_pow_right (by decide) a))
  apply (mul_le_mul_of_nonneg_left (u_anti hk (Nat.zero_le _))
    (by positivity : (0:ℝ) ≤ 100*k)).trans
  have p := invU_pos hk 0
  rw [u,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast b

theorem u_error (hk : 2 ≤ k) : u k k ≤ csError k := by
  have small := u_anti hk (Nat.zero_le k)
  have p := smallInv_pos k
  have e : smallInv k ≤ invU k 0 := by
    rw [← smallInv_pow]
    exact Nat.le_self_pow (by positivity) _
  have n : 1 ≤ (normCost k:ℝ) := by exact_mod_cast (show 1 ≤ normCost k from normCost_pos hk)
  apply small.trans
  unfold u csError
  exact (inv_anti₀ (by positivity : 0 < (smallInv k:ℝ))
    (by exact_mod_cast e)).trans (le_mul_of_one_le_left (by positivity) n)

theorem eps_scale (hk : 2 ≤ k) : 10*k*epsilon k ≤ u k k ^ 3 := by
  have p := u_pos hk k
  have a : epsilon k ≤ u k k ^ 4 := pow_le_pow_of_le_one p.le (u_unit hk k) (by decide)
  have h : 10*k*u k k ≤ 1 := by linarith [u_small hk,show 0 ≤ (k:ℝ)*u k k by positivity]
  have e := mul_le_mul_of_nonneg_right h (pow_nonneg p.le 3)
  linarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 10*(k:ℝ))]

theorem eps_drop (hk : 2 ≤ k) : 4*epsilon k ≤ increment k := by
  have p := u_pos hk k
  have q : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have a : epsilon k ≤ u k k ^ 11 := pow_le_pow_of_le_one p.le (u_unit hk k) (by decide)
  have h : 4*u k k ≤ 1 := by nlinarith [u_small hk]
  unfold increment
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg p.le 10)]

theorem eps_unit (hk : 2 ≤ k) : epsilon k ≤ 1 := pow_le_one₀ (u_pos hk _).le (u_unit hk _)

theorem prob_step (hk : 2 ≤ k) (hm : 1 ≤ m) :
    2*prob k (m+1) = prob k m * γ k ^ (2^m) := by
  cases m with
  | zero => omega
  | succ m =>
    unfold prob γ
    rw [invP,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow,inv_pow]
    have p := invP_pos hk (m+1)
    field_simp

theorem prob_room (hk : 2 ≤ k) (mk : m+1 ≤ k) :
    (2:ℝ)^m * (8*csError k) ≤ prob k (m+1) := by
  have b := (Nat.mul_le_mul_right (normCost k) (Nat.mul_le_mul_right (invP k (m+1))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m+3 ≤ k+5)))).trans (precost hk mk)
  rw [pow_add (2:ℕ) m] at b
  have c : (2:ℝ)^m * 8 * invP k (m+1) * normCost k ≤ smallInv k := by
    exact_mod_cast b
  have p := invP_pos hk (m+1)
  have q := smallInv_pos k
  unfold csError prob
  rw [← mul_assoc 8,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
#print axioms eps_scale
#print axioms prob_room
end Folk
