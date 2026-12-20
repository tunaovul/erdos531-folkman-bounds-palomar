module

public import Erdos531FolkmanBounds.Lower.Middle

@[expose] public section

namespace FolkLower
variable {k n N d : ℕ}

def Fits (k N : ℕ) := 32*(2^k)^2 * N^(k-1) ≤ k.factorial * (k-1).factorial * 2^(2^k)
def Large (k N : ℕ) := 2^(2^k / (k-1)) ≤ N

theorem factorial_lower (hk : 10 ≤ k) : 32*(2^k)^2 ≤ k.factorial * (k-1).factorial := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h : k.factorial = k*(k-1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ 2 k]
    calc
      _ = 4 * (32*(2^k)^2) := by ring
      _ ≤ (k+1)*k * (k.factorial * (k-1).factorial) :=
        Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by rw [h]; ring

theorem enlarge (hk : 10 ≤ k) (h : Fits k N) :
    ∃ L, N ≤ L ∧ Fits k L ∧ Large k L := by
  let B := 2^(2^k / (k-1))
  by_cases hb : B ≤ N
  · exact ⟨N,le_rfl,h,hb⟩
  refine ⟨B, by omega, ?_,le_rfl⟩
  apply Nat.mul_le_mul (factorial_lower hk)
  unfold B
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem small_pow (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem factorial_upper (n : ℕ) :
    (n+1).factorial * n.factorial ≤ 2^((n+1)*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      _ = ((n+2)*(n+1))*((n+1).factorial * n.factorial) := by
        rw [Nat.factorial_succ (n+1), Nat.factorial_succ n]; ring
      _ ≤ (2^(n+1)*2^(n+1)) * 2^((n+1)*n) :=
        Nat.mul_le_mul (Nat.mul_le_mul (small_pow _) ((Nat.le_succ _).trans (small_pow _))) ih
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

theorem square_small (hk : 10 ≤ k) : 8*k*(k+1) ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; nlinarith

theorem height (hk : 10 ≤ k) (h : Fits k N) (hp : 0 < N) : 4*(k * H N) ≤ 5*2^k := by
  obtain _|n := k
  · omega
  unfold Fits at h
  rw [Nat.add_sub_cancel] at h
  have he : Nat.log 2 N * n ≤ (n+1)*n + 2^(n+1) := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    rw [pow_mul, pow_add]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne') n).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans
        (h.trans (Nat.mul_le_mul_right _ (factorial_upper n))))
  have hh : H N * n ≤ (n+2)*n + 2^(n+1) := by unfold H; nlinarith
  have hs := square_small hk
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  linarith only [Nat.mul_le_mul_left (8*(n+1)) hh, Nat.mul_le_mul_right n hs,
    Nat.mul_le_mul_right (2^(n+1)) (show 8 ≤ n by omega)]

theorem small_log (hk : 10 ≤ k) : k ≤ 2^(k-6) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [show k+1-6 = k-6+1 by omega,pow_succ]; omega

theorem exp_room (hn : 9 ≤ n) : n * (6*n + 1) ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

theorem exp_ratio (hd : 1 ≤ d) (hl : d ≤ n) : n * 2^d ≤ d * 2^n := by
  induction n,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith [Nat.mul_le_mul_right (2^d) (hd.trans hn)]

theorem exp_bound (hk : 10 ≤ k) (hd : 1 ≤ d) (hl : d ≤ k-1) :
    k + k + ((k-6)+3*k)*d + 2^d ≤ (2^k / (k-1))*d := by
  obtain _|n := k
  · omega
  rw [Nat.add_sub_cancel] at hl ⊢
  have hr := exp_room (show 9 ≤ n by omega)
  have hp := Nat.lt_mul_div_succ (2^(n+1)) (show 0 < n by omega)
  rw [pow_succ] at hp
  have he : n*(6*n) + 2^n ≤ n * (2^(n+1) / n) := by
    rw [pow_succ]
    nlinarith
  have h : 6*n*d + 2^d ≤ (2^(n+1) / n)*d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [Nat.mul_le_mul_right d he, exp_ratio hd hl]
  have e : n+1-6+3*(n+1)+2*(n+1) = 6*n := by omega
  nlinarith [Nat.mul_le_mul_right d e.le, Nat.mul_le_mul_left (2*(n+1)) hd]

theorem large_pos (h : Large k N) : 0 < N :=
  (Nat.two_pow_pos _).trans_le h

theorem rank_saving (hk : 10 ≤ k) (h : Fits k N) (hp : Large k N)
    (hd : 1 ≤ d) (hl : d ≤ k-1) :
    64*k * H N * (k * M k N)^d * 2^(2^d) ≤ N^d := by
  have hh : H N ≤ 2^k := by
    have hh := height hk h (large_pos hp)
    nlinarith
  have hM : M k N ≤ 2^(3*k) := by
    unfold M
    rw [show 3*k = k+(k+k) by ring, pow_add, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold H at hh; omega))
  have h1 : 64*k ≤ 2^k := by
    refine (Nat.mul_le_mul_left 64 (small_log hk)).trans ?_
    change 2^6 * 2^(k-6) ≤ _
    rw [← pow_add, Nat.add_sub_of_le (by omega : 6 ≤ k)]
  calc
    _ ≤ 2^k * 2^k * (2^(k-6) * 2^(3*k))^d * 2^(2^d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1 hh)
        (Nat.pow_le_pow_left (Nat.mul_le_mul (small_log hk) hM) d))
    _ ≤ (2^(2^k / (k-1)))^d := by
      rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (exp_bound hk hd hl)
    _ ≤ _ := Nat.pow_le_pow_left hp d

#print axioms factorial_lower
#print axioms enlarge
#print axioms small_pow
#print axioms factorial_upper
#print axioms square_small
#print axioms height
#print axioms small_log
#print axioms exp_room
#print axioms exp_ratio
#print axioms exp_bound
#print axioms large_pos
#print axioms rank_saving
end FolkLower
