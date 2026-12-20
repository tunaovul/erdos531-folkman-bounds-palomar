module

public import Erdos531FolkmanBounds.Tower4.StageSize

/-! REPORT7 §7 (10) and line 365. The invariant after j restarts
is n ≤ L^(R^j). The stronger sliding lemma allows initial length n. -/

@[expose] public section

namespace Folk

variable {k m n j L T : ℕ}
def restarts (k : ℕ) := 4*invU k k ^ 10 + 1

theorem E_step (k : ℕ) (hm : 1 ≤ m) :
    E k (m+1) = baseR k m ^ (10*invU k k ^ 10) := by
  cases m with
  | zero => omega
  | succ m => rw [E,baseR]

theorem restart_room (hk : 2 ≤ k) (hm : 1 ≤ m) (hj : j ≤ restarts k)
    {t : ℕ} (ht : t ≤ j+2) : baseR k m ^ t ≤ E k (m+1) := by
  rw [E_step k hm]
  apply Nat.pow_le_pow_right (baseR_pos hk hm)
  have : 0 < invU k k ^ 10 := pow_pos (invU_pos hk k) _
  unfold restarts at hj
  omega

theorem restart_size (hk : 2 ≤ k) (hm : 1 ≤ m) (hj : j ≤ restarts k)
    (size : 2^(E k (m+1) ^ 2) ≤ n) (current : n ≤ L ^ (baseR k m ^ j)) :
    StageSize k m L := by
  apply stage_size hk hm
  apply power_transfer (pow_pos (baseR_pos hk hm) _) _ current
  apply le_trans _ size
  apply Nat.pow_le_pow_right (by decide)
  rw [← pow_add]
  exact (restart_room hk hm hj (by omega)).trans (Nat.le_self_pow (by decide) _)

theorem restart_next (current : n ≤ L ^ (baseR k m ^ j)) (next : L ≤ T ^ baseR k m) :
    n ≤ T ^ (baseR k m ^ (j+1)) := by
  rw [pow_succ' (baseR k m),pow_mul]
  exact current.trans (Nat.pow_le_pow_left next _)

theorem restart_finish (hk : 2 ≤ k) (hm : 1 ≤ m) (hj : j ≤ restarts k)
    (current : n ≤ L ^ (baseR k m ^ j)) (T : ℕ) (tp : 0 < T) (len : L ≤ T ^ baseR k m) :
    n ≤ T ^ E k (m+1) :=
  (restart_next current len).trans
    (Nat.pow_le_pow_right tp (restart_room hk hm hj (by omega)))

#print axioms restart_size
#print axioms restart_finish
end Folk
