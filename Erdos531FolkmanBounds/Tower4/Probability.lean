module

public import Erdos531FolkmanBounds.Tower4.Tower

/-! REPORT7 §7 lines 334, 359, 367. A coarse explicit lower bound
on the success probability, with room for the normalization in (11). -/

@[expose] public section

namespace Folk
variable {k m : ℕ}

theorem invP_pos (hk : 2 ≤ k) (m : ℕ) : 0 < invP k m := by
  induction m with
  | zero => rw [invP]; decide
  | succ m ih =>
    cases m with
    | zero => rw [invP]; decide
    | succ m => rw [invP]; positivity

theorem invP_bound (hk : 2 ≤ k) (m : ℕ) :
    invP k m ≤ (2*(10*k^4))^(2^m) := by
  let A := 10*k^4
  have a : 0 < A := by unfold A; positivity
  induction m with
  | zero => rw [invP]; exact Nat.one_le_pow _ _ (by positivity)
  | succ m ih =>
    cases m with
    | zero =>
      rw [invP]
      exact (Nat.le_mul_of_pos_right _ a).trans (Nat.le_self_pow (by decide) _)
    | succ m =>
      rw [invP,pow_succ (2:ℕ) (m+1),mul_two,pow_add (2*(10*k^4))]
      have t : 2*(10*k^4)^(2^(m+1)) ≤ (2*(10*k^4))^(2^(m+1)) := by
        rw [mul_pow (2:ℕ) (10*k^4)]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity : 2^(m+1) ≠ 0) _)
      apply le_trans _ (Nat.mul_le_mul ih t)
      exact le_of_eq (by ring)

def normCost (k : ℕ) := (8*k^2)^k
def smallInv (k : ℕ) := 2^(2^(9*k))

theorem invP_upper (hk : 2 ≤ k) (mk : m ≤ k) :
    invP k m ≤ 2^(2^(4*k)) := by
  have a : 2*(10*k^4) ≤ 2^(7*k) := by
    rw [← mul_assoc]
    apply (Nat.mul_le_mul (by decide : 2*10 ≤ 2^5)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 4)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (invP_bound hk m).trans
  apply (Nat.pow_le_pow_left a _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have e : 7*k ≤ 2^(3*k) := (by omega : 7*k ≤ 10*k).trans (ten_k hk)
  apply (Nat.mul_le_mul e (Nat.pow_le_pow_right (by decide : 0 < 2) mk)).trans
  rw [← pow_add,show 3*k+k = 4*k by omega]

theorem normCost_le (hk : 2 ≤ k) : normCost k ≤ 2^(2^(6*k)) := by
  apply (Nat.pow_le_pow_left ((by nlinarith : 8*k^2 ≤ 100*k^2).trans (hundred_sq hk)) k).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((by nlinarith : 6*k*k ≤ 100*k^2).trans (hundred_sq hk))

theorem smallInv_pow (k : ℕ) : smallInv k ^ (2^k) = invU k 0 := by
  rw [smallInv,invU,← pow_mul,← pow_add,show 9*k+k=10*k by omega]

theorem precost (hk : 2 ≤ k) (mk : m ≤ k) :
    2^(k+5) * invP k m * normCost k ≤ smallInv k := by
  have a : k+5 ≤ 2^(6*k) := (by omega : k+5 ≤ 6*k).trans Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) a)
    (invP_upper hk mk)) (normCost_le hk)).trans
  rw [← pow_add,← pow_add,smallInv]
  apply Nat.pow_le_pow_right (by decide)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*k ≤ 6*k)
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6*k+2 ≤ 9*k)
  rw [pow_add] at c
  omega

theorem E_lower (hk : 2 ≤ k) (hm : 1 ≤ m) : bigB k ≤ E k m := by
  have a : bigB k ≤ bigB k^10 := Nat.le_self_pow (by decide) _
  have p := bigB_pos k
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact a
    | succ m =>
      rw [E]
      have b := ih (by omega)
      have v := invU_pos hk k
      exact b.trans ((Nat.le_mul_of_pos_right _ (pow_pos p 10)).trans
        (Nat.le_self_pow (by positivity) _))

theorem collision_cost (hk : 2 ≤ k) : k^2 * invP k k < E k k := by
  have p : k^2 < 2^(2^(6*k)) := (by nlinarith : k^2 < 100*k^2).trans_le
    ((hundred_sq hk).trans (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le))
  apply lt_of_lt_of_le _ (E_lower hk (by omega : 1 ≤ k))
  apply (Nat.mul_lt_mul_of_lt_of_le p (invP_upper hk le_rfl) (by positivity)).trans_le
  rw [← pow_add,bigB]
  apply Nat.pow_le_pow_right (by decide)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*k ≤ 6*k)
  have c : 2^(6*k+1) ≤ 2^(2^(200*k)) :=
    Nat.pow_le_pow_right (by decide) ((by omega : 6*k+1 ≤ 200*k).trans Nat.lt_two_pow_self.le)
  rw [pow_succ] at c
  omega
#print axioms collision_cost
#print axioms precost
end Folk
