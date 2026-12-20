module

public import Erdos531FolkmanBounds.Tower3.MomentDistinct

/-! Compare the actual integer thresholds to the height-three tower.
The exponent for the X factor is at most 2^(44k). -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k : ℕ}

theorem X_upper (hk : 2 ≤ k) :
    X k 1 ((radius k (Z₀ k))^4) ≤ 2^(2^(44*k)) := by
  have r : radius k (Z₀ k) ≤ 2^(6*k + 2^(40*k)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (thousand_k hk)
  unfold X
  rw [one_mul,← pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r _)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have t : 2^(6*k) ≤ 2^(40*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have u : 6*k ≤ 2^(6*k) := Nat.lt_two_pow_self.le
  have z : 2^(40*k+7) ≤ 2^(44*k) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at z
  have v := hundred_sq hk
  omega

def factor (k : ℕ) := 20*reciprocal k

theorem factor_pos (k : ℕ) : 0 < factor k := Nat.mul_pos (by decide) (recip_pos _)

theorem cost_upper (hk : 2 ≤ k) (m : ℕ) :
    countCost k m ≤ (fee k ^ 10)^(factor k ^ m) := by
  have p := fee_pos hk
  induction m with
  | zero => rw [countCost,pow_zero,pow_one]
  | succ m ih =>
    have b : fee k^10 ≤ (fee k^10)^(factor k^m) :=
      Nat.le_self_pow (pow_ne_zero _ (factor_pos k).ne') _
    rw [countCost]
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul ih b) _).trans
    rw [← sq,← pow_mul,← pow_mul,pow_succ (factor k)]
    exact le_of_eq (by unfold factor; ring_nf)

theorem factor_upper (hk : 2 ≤ k) : factor k ≤ 2^(23*k) := by
  unfold factor reciprocal
  apply (Nat.mul_le_mul_right _ (by decide : 20 ≤ 2^5)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tower_exp (hk : 2 ≤ k) :
    2^(44*k) * (2^(100*k^2)*(10^12)^k) * (10*k) * (30*k) * 2 * 10 *
      factor k^k * 2 ≤ 2^(200*k^2) := by
  have u : 30*k ≤ 2^(6*k) := (by omega : 30*k ≤ 1000*k).trans (thousand_k hk)
  have p : (10^12)^k ≤ (2^40)^k :=
    Nat.pow_le_pow_left (by decide : 10^12 ≤ 2^40) k
  have q := Nat.pow_le_pow_left (factor_upper hk) k
  have h := Nat.mul_le_mul_right 2 (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_right 2
      (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (2^(44*k)) (Nat.mul_le_mul_left (2^(100*k^2)) p))
        (ten_k hk)) u)) (by decide : 10 ≤ 2^4)) q)
  apply h.trans
  rw [← pow_mul (2:ℕ) 40,← pow_mul (2:ℕ) (23*k),← pow_add,← pow_add,
    ← pow_add,← pow_add,← pow_succ,← pow_add,← pow_add,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem tower (hk : 2 ≤ k) :
    2^(countCost k k ^ 2) ≤ (fun y : ℕ => 2 ^ y)^[3] (200*k^2) := by
  change 2^(countCost k k ^ 2) ≤ 2^(2^(2^(200*k^2)))
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.pow_le_pow_left (cost_upper hk k) 2).trans
  unfold fee C base B budget divisor
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (X_upper hk) _) _) _) _) _) _) _).trans
  simp only [← pow_mul (2:ℕ)]
  exact Nat.pow_le_pow_right (by decide) (tower_exp hk)

#print axioms X_upper
#print axioms factor_pos
#print axioms cost_upper
#print axioms factor_upper
#print axioms tower_exp
#print axioms tower
end Folk.Moment
