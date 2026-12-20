module

public import Erdos531FolkmanBounds.Lower.Dyadic
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

namespace FolkLower
variable {k n : ℕ}

theorem central_sq (s : ℕ) :
    (1+3*s) * s.centralBinom^2 ≤ (2^(2*s))^2 := by
  induction s with
  | zero => simp [Nat.centralBinom]
  | succ s ih =>
    have h : (1+3*(s+1)) * (2*(2*s+1))^2 ≤ 16 * (s+1)^2 * (1+3*s) := by
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
    calc
      _ = (1+3*(s+1)) * ((s+1) * (s+1).centralBinom)^2 := by ring
      _ ≤ _ := by
        rw [Nat.succ_mul_centralBinom_succ, mul_pow, ← mul_assoc]
        refine (Nat.mul_le_mul_right _ h).trans ?_
        rw [mul_assoc (16 * _), show 2*(s+1) = 2*s+2 by ring, pow_add]
        exact (Nat.mul_le_mul_left _ ih).trans (le_of_eq (by ring))

theorem middle_sq (k : ℕ) :
    (1+3*(k/2)) * (middle k)^2 ≤ (2^k)^2 := by
  let s := k/2
  rcases (show k = 2*s ∨ k = 2*s+1 by unfold s; omega) with he|he
  · rw [he, middle, show 2*s/2 = s by omega]
    exact central_sq s
  rw [he, middle, show (2*s+1)/2 = s by omega, pow_succ 2 (2*s)]
  have h : (2*s+1).choose s ≤ 2 * s.centralBinom := by
    have hh := Nat.choose_mul_succ_eq (2*s) s
    rw [show 2*s+1-s = s+1 by omega] at hh
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
    rw [← hh, Nat.centralBinom_eq_two_mul_choose]
    nlinarith
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans ?_
  rw [mul_pow, mul_left_comm, mul_pow]
  exact (Nat.mul_le_mul_left _ (central_sq s)).trans (le_of_eq (by ring))

theorem log_sq (t : ℕ) (ht : 5 ≤ t) : 4*(t+2)^2 ≤ 27*2^(t-2) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show t+1-2 = t-2+1 by omega, pow_succ 2 (t-2)]
    nlinarith

theorem middle_bound (hk : 10 ≤ k) : 2 * (middle k * (H k + 2)) ≤ 3 * 2^k := by
  have h : 4*(H k+2)^2 ≤ 9*(1+3*(k/2)) := by
    by_cases ht : H k < 5
    · have h1 : (H k + 2)^2 ≤ 6^2 := Nat.pow_le_pow_left (by omega) _
      omega
    have hh : 2^(H k - 2) ≤ k/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [← pow_succ, show H k - 2 + 1 = Nat.log 2 k by unfold H at *; omega]
      exact Nat.pow_log_le_self _ (by omega)
    have := log_sq (H k) (by omega)
    omega
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    _ = (4*(H k+2)^2) * (middle k)^2 := by ring
    _ ≤ _ := by
      refine (Nat.mul_le_mul_right _ h).trans ?_
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 9 (middle_sq k)).trans (le_of_eq (by ring))

#print axioms central_sq
#print axioms middle_sq
#print axioms log_sq
#print axioms middle_bound
end FolkLower
