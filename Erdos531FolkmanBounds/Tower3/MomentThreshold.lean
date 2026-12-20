module

public import Erdos531FolkmanBounds.Tower3.MomentR

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


def slack (k j : ℕ) : ℝ := 8^j/(16*8^k)
def threshold (k : ℕ) (α : ℝ) : ℕ → ℝ
  | 0 => α
  | j+1 => (1-slack k (j+1)) * (threshold k α j)^2
def target (k j : ℕ) (α : ℝ) := (1+slack k j/2) * α^(2^j)
def order (k : ℕ) := 2^(12*k)
def rare (k : ℕ) : ℕ := 2^(2^(4*k))
def penalty (k : ℕ) : ℕ := 2^(2^(6*k))

variable {k j : ℕ} {α : ℝ}

theorem slack_pos (k j : ℕ) : 0 < slack k j := by unfold slack; positivity
theorem slack_step (k j : ℕ) : slack k (j+1) = 8*slack k j := by
  unfold slack; rw [pow_succ]; ring

theorem slack_small (jk : j ≤ k) : slack k j ≤ 1/16 := by
  unfold slack
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) jk) (by norm_num)

theorem slack_floor (k j : ℕ) : 1 ≤ (2:ℝ)^(3*k+4) * slack k j := by
  unfold slack
  rw [pow_add,pow_mul,show (2:ℝ)^3 = 8 by norm_num,show (2:ℝ)^4 = 16 by norm_num,
    mul_comm _ (16:ℝ),mul_div_cancel₀ _ (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem threshold_nn (jk : j ≤ k) (ha : 0 ≤ α) : 0 ≤ threshold k α j := by
  cases j with
  | zero => exact ha
  | succ i =>
    rw [threshold]
    exact mul_nonneg (by linarith [slack_small jk]) (sq_nonneg _)

theorem threshold_lower (jk : j ≤ k) (ha : 0 ≤ α) :
    (1-4*slack k j/3)*α^(2^j) ≤ threshold k α j := by
  induction j with
  | zero =>
    rw [threshold,pow_zero,pow_one]
    exact mul_le_of_le_one_left ha (by linarith [slack_pos k 0])
  | succ i ih =>
    have s := slack_small jk
    have u := slack_step k i
    rw [threshold]
    have t := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-4*slack k i/3)
      (pow_nonneg ha _)) (ih (by omega)) 2
    apply le_trans _ (mul_le_mul_of_nonneg_left t (by linarith))
    rw [mul_pow,← pow_mul,← mul_assoc,pow_succ 2 i]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have m := mul_nonneg (by linarith : 0 ≤ 1-slack k (i+1))
      (sq_nonneg (4*slack k i/3))
    rw [u] at m ⊢
    nlinarith [sq_nonneg (slack k i)]

theorem reflected_target (jk : j+1 ≤ k) (ha : 0 ≤ α) :
    (1+slack k (j+1)/16)*target k (j+1) α ≤
    (1+slack k (j+1))*(threshold k α j)^2 := by
  have a := slack_small jk
  have s := slack_pos k (j+1)
  have u := slack_step k j
  have t := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-4*slack k j/3)
    (pow_nonneg ha _)) (threshold_lower (by omega : j ≤ k) ha) 2
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by positivity))
  rw [target,mul_pow,← pow_mul,pow_succ 2 j,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans (b := (1+slack k (j+1))*(1-slack k (j+1)/3))
  · nlinarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (4*slack k j/3)]

theorem amplify (hk : 2 ≤ k) (j : ℕ) :
    (penalty k : ℝ) ≤ (1+slack k (j+1)/16)^order k := by
  rw [slack_step]
  have y : (3*k+4)+1 ≤ 6*k := by omega
  have a : 1 ≤ ((2^(6*k):ℕ):ℝ)*(8*slack k j/16) := by
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) y) (by have := slack_pos k j; positivity))
    rw [pow_add]
    linarith [slack_floor k j]
  have g : (2:ℝ) ≤ (1+8*slack k j/16)^(2^(6*k)) :=
    (by linarith : (2:ℝ) ≤ 1+↑(2^(6*k):ℕ)*(8*slack k j/16)).trans (one_add_mul_le_pow (by linarith [slack_pos k j]) _)
  rw [order,show 12*k = 6*k+6*k by omega,pow_add,pow_mul,penalty,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (by norm_num) g _

theorem penalty_large (hk : 2 ≤ k) : k*rare k < penalty k := by
  apply (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := k)) (by unfold rare; positivity)).trans_le
  unfold rare penalty
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a : k ≤ 2^(4*k) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have b : 2^(4*k+1) ≤ 2^(6*k) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at b
  omega

#print axioms slack_pos
#print axioms slack_step
#print axioms slack_small
#print axioms slack_floor
#print axioms threshold_nn
#print axioms threshold_lower
#print axioms reflected_target
#print axioms amplify
#print axioms penalty_large
end Folk.Moment
