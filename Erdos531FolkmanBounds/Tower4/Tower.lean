module

public import Erdos531FolkmanBounds.Tower4.LocalInverse

/-! REPORT7 §7 lines 367–373. The final tower comparison. -/

@[expose] public section

namespace Folk
variable {k m : ℕ}

def topLog (k : ℕ) := 2^(2^(200*k))
def growth (k : ℕ) := 100*invU k k ^ 10

theorem bigB_pos (k : ℕ) : 0 < bigB k := by unfold bigB; positivity
theorem growth_min (hk : 2 ≤ k) : 100 ≤ growth k := by
  unfold growth
  exact Nat.le_mul_of_pos_right _ (pow_pos (invU_pos hk k) _)

theorem E_bound (hk : 2 ≤ k) (m : ℕ) : E k m ≤ 2^(growth k ^ m * topLog k) := by
  have g := growth_min hk
  have p : 0 < growth k := by omega
  have t : 0 < topLog k := by unfold topLog; positivity
  induction m with
  | zero => rw [E]; exact Nat.one_le_pow _ _ (by decide)
  | succ m ih =>
    cases m with
    | zero =>
      change (2^topLog k)^10 ≤ (2:ℕ)^(growth k^1*topLog k)
      rw [← pow_mul,pow_one,mul_comm]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    | succ m =>
      have a : 10 ≤ growth k^(m+1) :=
        (by omega : 10 ≤ growth k).trans (Nat.le_self_pow (by omega) _)
      have b := Nat.mul_le_mul_right (bigB k^10) ih
      rw [E]
      apply (Nat.pow_le_pow_left b _).trans
      change (2^(growth k^(m+1)*topLog k)*(2^topLog k)^10)^(10*invU k k^10) ≤ _
      rw [← pow_mul (2:ℕ) (topLog k),← pow_add,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [show m+2=m+1+1 by omega,pow_succ (growth k) (m+1)]
      calc
        _ ≤ (2*(growth k^(m+1)*topLog k))*(10*invU k k^10) := by
          apply Nat.mul_le_mul_right
          linarith [Nat.mul_le_mul_right (topLog k) a]
        _ = growth k^(m+1)*(20*invU k k^10)*topLog k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (by decide : 20 ≤ 100)))

theorem growth_le (hk : 2 ≤ k) : growth k ≤ 2^(2^(16*k)) := by
  have p := invU_pos hk k
  have a : 100 ≤ 2^(100*k^2) := by
    exact (by decide : 100 ≤ 2^7).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  apply le_trans _ (localX_bound hk)
  unfold localX growth
  apply Nat.mul_le_mul a
  exact (Nat.pow_le_pow_right p (by decide : 10 ≤ 40)).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) _)

theorem tower_exponent (hk : 2 ≤ k) :
    growth k^k * topLog k * 2 ≤ 2^(2^(300*k)) := by
  apply (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (growth_le hk) k))).trans
  unfold topLog
  rw [← pow_mul,← pow_add,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  have e : 2^(16*k)*k ≤ 2^(200*k) := by
    apply (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 200*k+2 ≤ 300*k)
  rw [pow_add 2 (200*k)] at b
  have c : 0 < 2^(200*k) := by positivity
  omega

theorem towerBound : TowerBound := by
  intro k hk
  change 2^(E k k^2) ≤ 2^(2^(2^(2^(300*k))))
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.pow_le_pow_left (E_bound hk k) 2).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (tower_exponent hk)

#print axioms towerBound
end Folk
