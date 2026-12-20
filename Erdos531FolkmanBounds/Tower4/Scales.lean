module

public import Erdos531FolkmanBounds.Tower4.Transfer
public import Mathlib.Tactic.FieldSimp

/-! Numerical comparisons at the scales of REPORT7 §3. -/

@[expose] public section

open Finset
namespace Folk

theorem inv_gap {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {a b : ℕ} (lt : a < b) : 1000000 * r⁻¹^a ≤ r⁻¹^b := by
  rw [inv_pow,inv_pow,← div_eq_mul_inv,← one_div (r^b),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact pow_gap hr sm lt

theorem scale_lower {r : ℝ} {a b N : ℕ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (lt : a < b) (large : r⁻¹^b ≤ N) :
    1000000 ≤ r^a * N := by
  have h := (inv_gap hr sm lt).trans large
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm] at h
  exact h

theorem scale_bounds {r : ℝ} {a b N : ℕ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (ha : 0 < a) (lt : a < b) (large : r⁻¹^b ≤ N) :
    0 < shrink N r a ∧ (shrink N r a : ℝ) ≤ r^a * N ∧
    2*shrink N r a ≤ N ∧ 2*(N:ℝ) ≤ 3*r⁻¹^a * shrink N r a := by
  have lo := scale_lower hr sm lt large
  have low : r^a * N < (shrink N r a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : (shrink N r a : ℝ) ≤ r^a * N := Nat.floor_le (by positivity)
  have u := pow_gap hr sm ha
  rw [pow_zero] at u
  refine ⟨?_,hi,?_,?_⟩
  · have : (0 : ℝ) < shrink N r a := by linarith
    exact_mod_cast this
  · have g : 2*r^a ≤ 1 := by linarith [pow_pos hr a]
    have h : 2*(shrink N r a : ℝ) ≤ N := by
      linarith [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg N)]
    exact_mod_cast h
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

theorem D_comp {L N : ℕ} (hl : 0 < L) (fit : 2*L ≤ N) {C : ℝ}
    (cost : 2*(N:ℝ) ≤ C * L) {x : ℤ} (mx : x ∈ box L) : D L x ≤ C * D N x := by
  have hn : 0 < N := by omega
  have l : (0:ℝ) < L := by exact_mod_cast hl
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have m : x ∈ box N := by simp only [box,mem_Icc] at *; omega
  have b : |(x:ℝ)| ≤ L := by
    rw [box,mem_Icc] at mx
    rw [abs_le]
    exact_mod_cast mx
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left (le_trans (by positivity) cost) l
  apply (D_le hl _).trans
  have hh : 1/(2*(N:ℝ)) ≤ D N x := by
    have p : 2*(L:ℝ) ≤ N := by exact_mod_cast fit
    rw [D_inside m,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 2*|(x:ℝ)| ≤ N by linarith) n.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hc)
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ l (by positivity),one_mul]
  exact cost

theorem slope_cost {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30) :
    (3*r⁻¹^1000)^3 * r^5000 ≤ r^12/4 := by
  have h : (3*r⁻¹^1000)^3 * r^5000 = 27 * r^2000 := by
    rw [mul_pow,← pow_mul,inv_pow,show 1000*3 = 3000 by decide,
      show r^5000 = r^3000*r^2000 by rw [← pow_add]]
    rw [← mul_assoc,mul_assoc ((3:ℝ)^3),inv_mul_cancel₀ (by positivity)]
    ring
  rw [h]
  linarith [pow_gap hr sm (show 12 < 2000 by decide),pow_pos hr 2000]

theorem arc_scales {r : ℝ} {N : ℕ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (large : r⁻¹^(10^8:ℕ) ≤ N) :
    192*(r⁻¹^8100/N) < 1 ∧ 218*(r⁻¹^8100/N) ≤ r⁻¹^10000/N ∧
    110*(r⁻¹^8100/N) ≤ r⁻¹^10000/N := by
  have n : (0:ℝ) < N := lt_of_lt_of_le (by positivity) large
  have u := (inv_gap hr sm (show 8100 < 10^8 by decide)).trans large
  have v := inv_gap hr sm (show 8100 < 10000 by decide)
  have p : 0 < r⁻¹^8100 := by positivity
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ n,
    div_le_div_iff_of_pos_right n,div_le_div_iff_of_pos_right n]
  constructor
  · linarith
  constructor <;> linarith
#print axioms arc_scales
end Folk
