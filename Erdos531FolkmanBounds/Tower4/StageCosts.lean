module

public import Erdos531FolkmanBounds.Tower4.LayoutBuild

/-! REPORT7 §7 line 365. Sizes for an individual counting stage. -/

@[expose] public section

namespace Folk
variable {k m L a X Y t : ℕ}

def baseR (k m : ℕ) := E k m * bigB k ^ 10

theorem eps_cost (hk : 2 ≤ k) : 16 * invEps k ≤ bigB k := by
  have a : 2^(12*k) * 100 + 4 ≤ 2^(200*k) := by
    have x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12*k+7 ≤ 200*k)
    rw [pow_add] at x
    have y : 0 < 2^(12*k) := by positivity
    omega
  apply (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (invU_bound hk) 100)).trans
  rw [← pow_mul, mul_comm]
  change 2^(2^(12*k)*100)*2^4 ≤ 2^(2^(2^(200*k)))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (a.trans Nat.lt_two_pow_self.le)

theorem k_cost (hk : 2 ≤ k) : 2*k^2 ≤ bigB k := by
  apply (show 2*k^2 ≤ 100*k^2 by omega).trans
  apply (hundred_sq hk).trans
  exact Nat.pow_le_pow_right (by decide) ((by omega : 6*k ≤ 200*k).trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))

theorem floor_sq (ha : 0 < a) (h : 4*a^2 ≤ L) : L ≤ (L/a)^2 := by
  have lo : 4*a ≤ L/a := (Nat.le_div_iff_mul_le ha).mpr (by nlinarith)
  have hi := Nat.mod_add_div L a
  have r := Nat.mod_lt L ha
  nlinarith [Nat.mul_le_mul_right (L/a) lo]

theorem power_transfer (ha : 0 < a) (low : 2^(t*a) ≤ Y) (up : Y ≤ X^a) : 2^t ≤ X := by
  rw [pow_mul] at low
  exact le_of_pow_le_pow_left₀ ha.ne' (Nat.zero_le _) (low.trans up)

theorem cost_sq (h : 2^(t*2) ≤ X) : t^2 ≤ X := by
  rw [pow_mul] at h
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans h

theorem baseR_min (hk : 2 ≤ k) (m : ℕ) : 4*bigB k * E k m ≤ baseR k m := by
  have b : 4 ≤ bigB k := by have := invEps_pos hk; have := eps_cost hk; omega
  rw [baseR,mul_comm (E k m)]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ b).trans (by
    rw [← sq]
    exact Nat.pow_le_pow_right (bigB_pos k) (by decide))

#print axioms eps_cost
#print axioms floor_sq
end Folk
