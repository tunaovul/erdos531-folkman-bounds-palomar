module

public import Erdos531FolkmanBounds.Tower3.MomentLocal

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


def bump (k : ℕ) : ℝ := 1/2^(20*k)
def floorMass (k : ℕ) : ℝ := 1/2^(6*k)

variable {k m : ℕ} {α : ℝ}

theorem floor_pos (k : ℕ) : 0 < floorMass k := by unfold floorMass; positivity
theorem bump_pos (k : ℕ) : 0 < bump k := by unfold bump; positivity

theorem floor_mean (hk : 2 ≤ k) : floorMass k ≤ γ k := by
  have c : 10*k^4 ≤ 2^(6*k) := by
    apply (Nat.mul_le_mul (by decide : 10 ≤ 2^4)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 4)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [γ,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast c)

theorem floor_slack (hk : 2 ≤ k) (m : ℕ) : floorMass k ≤ slack k m / 4 := by
  rw [floorMass,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm (slack k m)]
  have t : 3*k+4+2 ≤ 6*k := by omega
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) t) (slack_pos k m).le)
  rw [pow_add _ _ 2]; linarith [slack_floor k m]

theorem small_growth {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (small : 2*n*x ≤ 1) :
    (1+x)^n ≤ 1+2*n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at small ⊢
    rw [pow_succ]
    have u := ih (by linarith)
    apply (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ 1+x)).trans
    nlinarith [mul_le_mul_of_nonneg_right small hx]

theorem drift (hk : 2 ≤ k) (mk : m ≤ k) (ha : γ k ≤ α) :
    (α + bump k)^(2^m) + (floorMass k)^(2^m+1) ≤ target k m α := by
  have fp := floor_pos k
  have fa := (floor_mean hk).trans ha
  have ap := fp.trans_le fa
  have fs := floor_slack hk m
  have sp := slack_pos k m
  have a : 2*↑(2^m:ℕ)*bump k ≤ floorMass k * floorMass k := by
    unfold bump floorMass
    rw [← mul_div_assoc,mul_one,one_div_mul_one_div,div_le_div_iff₀ (by positivity)
      (by positivity),one_mul]
    push_cast
    rw [← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have u : 2*↑(2^m:ℕ)*(bump k/α) ≤ slack k m/4 := by
    rw [← mul_div_assoc,div_le_iff₀ ap]
    exact a.trans (mul_le_mul fs fa fp.le (by positivity))
  have t := small_growth (div_nonneg (bump_pos k).le ap.le) (2^m)
    (u.trans (by linarith [slack_small mk]))
  have b : (α+bump k)^(2^m) ≤ (1+slack k m/4)*α^(2^m) := by
    have e : α + bump k = (1+bump k/α)*α := by field_simp
    rw [e,mul_pow]
    exact mul_le_mul_of_nonneg_right (t.trans (by linarith)) (by positivity)
  rw [target,pow_succ' (floorMass k)]
  have e := mul_le_mul fs (pow_le_pow_left₀ fp.le fa (2^m)) (by positivity) (by positivity)
  linarith only [b,e]

#print axioms floor_pos
#print axioms bump_pos
#print axioms floor_mean
#print axioms floor_slack
#print axioms small_growth
#print axioms drift
end Folk.Moment
