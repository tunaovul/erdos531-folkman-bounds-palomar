module

public import Erdos531FolkmanBounds.Tower3.MomentExtend

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


/- The stage threshold uses C², so the input length for the local step
is at least 2^(C²). -/
def fee (k : ℕ) := C k ^ 2
def reciprocal (k : ℕ) := 2^(20*k)
def countCost (k : ℕ) : ℕ → ℕ
  | 0 => fee k ^ 10
  | m+1 => (countCost k m * fee k ^ 10)^(10*reciprocal k)
def stageCost (k m : ℕ) := countCost k m * fee k ^ 10
def short (k L : ℕ) := L/(4*Z₀ k)
def noiseLen (k K : ℕ) := K/Z₀ k

variable {k m : ℕ}

theorem recip_pos (k : ℕ) : 0 < reciprocal k := by unfold reciprocal; positivity
theorem fee_pos (hk : 2 ≤ k) : 0 < fee k := by
  have t := base_big hk
  unfold fee C; positivity

theorem fee_margin (hk : 2 ≤ k) : 16 * Z₀ k ≤ fee k := by
  have b : Z₀ k ≤ C k := (B_big hk (Zpos k)).trans
    (Nat.le_self_pow (by positivity : 30*k ≠ 0) _)
  have s : 16 ≤ Z₀ k := by
    unfold Z₀
    exact (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide)
      ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  rw [fee,sq]
  exact Nat.mul_le_mul (s.trans b) b

theorem noise_margin (hk : 2 ≤ k) : invEps k ≤ Z₀ k := by
  apply (Nat.pow_le_pow_left (invU_bound hk) 100).trans
  rw [← pow_mul,Z₀]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left _ (by decide : 100 ≤ 2^7)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem k_margin (hk : 2 ≤ k) : 2*k^2 ≤ fee k := by
  have e : 2^(6*k) ≤ Z₀ k := Nat.pow_le_pow_right (by decide)
    ((by omega : 6*k ≤ 40*k).trans Nat.lt_two_pow_self.le)
  exact (by omega : 2*k^2 ≤ 100*k^2).trans ((hundred_sq hk).trans (e.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans (fee_margin hk))))

theorem count_min (hk : 2 ≤ k) (m : ℕ) : fee k ≤ countCost k m := by
  have p := fee_pos hk
  have r := recip_pos k
  cases m with
  | zero => rw [countCost]; exact Nat.le_self_pow (by decide) _
  | succ m =>
    rw [countCost]
    have pos (j : ℕ) : 0 < countCost k j := by
      induction j with
      | zero => rw [countCost]; positivity
      | succ j ih => rw [countCost]; positivity
    exact (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (pos m)).trans (Nat.le_self_pow (by positivity) _))

theorem stage_min (hk : 2 ≤ k) (m : ℕ) : 4*fee k * countCost k m ≤ stageCost k m := by
  have b : 4 ≤ fee k := by have := Zpos k; have := fee_margin hk; omega
  rw [stageCost,mul_comm (countCost k m)]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ b).trans (by
    rw [← sq]; exact Nat.pow_le_pow_right (fee_pos hk) (by decide))

theorem stage_pos (hk : 2 ≤ k) (m : ℕ) : 0 < stageCost k m :=
  Nat.mul_pos ((fee_pos hk).trans_le (count_min hk m)) (pow_pos (fee_pos hk) _)

#print axioms recip_pos
#print axioms fee_pos
#print axioms fee_margin
#print axioms noise_margin
#print axioms k_margin
#print axioms count_min
#print axioms stage_min
#print axioms stage_pos
end Folk.Moment
