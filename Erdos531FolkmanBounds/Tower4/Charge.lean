module

public import Erdos531FolkmanBounds.Tower4.FinalLength

/-! REPORT7 §5.3 lines 264–268. Each round costs the square of the
recursive divisor times a fixed reserve. -/

@[expose] public section

noncomputable section
open Real
namespace Folk
variable {k n b J : ℕ} {r A η c : ℝ}

def innerCost (k n b : ℕ) (r : ℝ) := cost k (n+1) (100*b*k^2) (tol r)
def charge (k : ℕ) (c : ℝ) := reserve k*c^2

theorem inner_unit (m : Margins k b η r) : 1 ≤ innerCost k n b r := by
  have hr := m.pos
  unfold innerCost cost tol
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem charge_ge (hk : 2 ≤ k) (hc : 1 ≤ c) : c ≤ charge k c := by
  unfold charge
  have t : c ≤ c^2 := by nlinarith
  exact t.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith [reserve_big hk]))

theorem higher_cost (hk : 2 ≤ k) (nk : n+2 ≤ k) (hb : 1 ≤ b)
    (he : 0 < η) (hs : η ≤ 1/2^20) :
    (charge k (innerCost k n b (roundR k b η)))^(rounds k b η+1) ≤
      (2:ℝ)^exponentA k (n+2) b η := by
  let E := exponentA k (n+1) (100*b*k^2) (tol (roundR k b η))
  let A := exponentA k (n+2) b η
  let J := rounds k b η
  have h := budget hk hb (by omega : 1 ≤ n+2) nk he hs
  have a : E ≤ A^((1:ℝ)/10) := (lengthCheck k (n+2) b η hk (by omega) nk hb he hs).1
  have bnd : 3+(J:ℝ)*(100*(k:ℝ)^2+2*A^((1:ℝ)/10)) < A/2 :=
    (lengthCheck k (n+2) b η hk (by omega) nk hb he hs).2
  change (reserve k*((2:ℝ)^E)^2)^(J+1) ≤ 2^A
  unfold reserve
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) E 2,
    ← Real.rpow_natCast (2:ℝ) (100*k^2),← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have j : 1 ≤ (J:ℝ) := by exact_mod_cast h.jp
  have ap : 0 < A := lt_of_lt_of_le (by positivity) h.minA
  have u : 0 ≤ 100*(k:ℝ)^2+2*A^((1:ℝ)/10) := by positivity
  linarith [mul_le_mul (by linarith : 100*(k:ℝ)^2+E*2 ≤ 100*(k:ℝ)^2+2*A^((1:ℝ)/10))
    (by linarith : (J:ℝ)+1 ≤ 2*J) (by positivity) u]

theorem reserve_scale {M : ℕ} (h : Budget k b η r A J) (hm : 0 < M)
    (big : reserve k*2^A ≤ logb 2 M) : r⁻¹^(10^8:ℕ) ≤ M := by
  have u := (one_le_inv₀ h.pos).mpr (show r ≤ 1 by linarith [h.small])
  have hk := h.hk
  have p : 0 ≤ logb 2 M := logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ M from hm))
  exact (pow_le_pow_right₀ u (by omega : 10^8 ≤ 10^9*k)).trans
    (reserve_length h hm (by linarith))

#print axioms higher_cost
end Folk
