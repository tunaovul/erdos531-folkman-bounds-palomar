module

public import Erdos531FolkmanBounds.Tower4.LocalTolerance

/-! REPORT7 §6 lines 284,315–319. Explicit estimates on the integer
reciprocals and the flattening parameters. -/

@[expose] public section

noncomputable section
namespace Folk
variable {k n : ℕ}

theorem thousand_k (hk : 2 ≤ k) : 1000*k ≤ 2^(6*k) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10+k ≤ 6*k))
  rw [pow_add]
  exact Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le

theorem ten_k (hk : 2 ≤ k) : 10*k ≤ 2^(3*k) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4+k ≤ 3*k))
  rw [pow_add]
  exact Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le

theorem hundred_sq (hk : 2 ≤ k) : 100*k^2 ≤ 2^(6*k) := by
  have h := Nat.mul_le_mul (ten_k hk) (ten_k hk)
  rw [← pow_add,show 3*k+3*k=6*k by omega] at h
  linarith

theorem invU_bound (hk : 2 ≤ k) : invU k k ≤ 2^(2^(12*k)) := by
  let D := (100*k)^(10*k)
  have a : D ≤ 2^(2^(10*k)) := by
    have b : 100*k ≤ 2^(6*k) := (by omega : 100*k ≤ 1000*k).trans (thousand_k hk)
    apply (Nat.pow_le_pow_left b (10*k)).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((by nlinarith : 6*k*(10*k) ≤ 100*k^2).trans
      ((hundred_sq hk).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have h (i : ℕ) : invU k i * D ≤ 2^(2^(10*k+i+1)) := by
    induction i with
    | zero =>
      rw [invU,Nat.add_zero,pow_succ 2 (10*k),pow_mul (2:ℕ) (2^(10*k)) 2,sq]
      exact Nat.mul_le_mul_left _ a
    | succ i ih =>
      have eq : invU k (i+1)*D = (invU k i*D)^2 := by
        rw [invU,mul_pow (invU k i) D,sq D,mul_assoc]
      rw [eq,show 10*k+(i+1)+1=10*k+i+1+1 by omega,
        pow_succ 2 (10*k+i+1),pow_mul (2:ℕ) (2^(10*k+i+1)) 2]
      exact Nat.pow_le_pow_left ih _
  have p : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  exact (Nat.le_mul_of_pos_right _ p).trans ((h k).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))))

def localX (k : ℕ) := 2^(100*k^2) * (1000*k*invU k k)^40

theorem localX_bound (hk : 2 ≤ k) : localX k ≤ 2^(2^(16*k)) := by
  have h : 1000*k ≤ 2^(2^(12*k)) := (thousand_k hk).trans
    (Nat.pow_le_pow_right (by decide) ((by omega : 6*k ≤ 12*k).trans Nat.lt_two_pow_self.le))
  have a := Nat.mul_le_mul h (invU_bound hk)
  rw [← pow_add] at a
  apply (Nat.mul_le_mul_left (2^(100*k^2)) (Nat.pow_le_pow_left a 40)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have b := (hundred_sq hk).trans (Nat.pow_le_pow_right (by decide) (by omega : 6*k ≤ 12*k))
  have c : 2^7 * 2^(12*k) ≤ 2^(16*k) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at c
  omega

def localExp (k : ℕ) := 2^(2^(60*k))
def localCost (k : ℕ) := 2^localExp k
theorem localExp_bound (hk : 2 ≤ k) (nk : n+1 ≤ k) :
    localX k ^ ((10^12:ℕ)^(n+1)) ≤ localExp k := by
  have a : (10^12:ℕ)^(n+1) ≤ 2^(40*k) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 10^12 ≤ (2:ℕ)^40) _).trans
      (Nat.pow_le_pow_right (by decide) nk)
  apply (Nat.pow_le_pow_left (localX_bound hk) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left _ a).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms invU_bound
#print axioms localExp_bound
end Folk
