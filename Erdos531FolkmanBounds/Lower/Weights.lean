module

public import Erdos531FolkmanBounds.Lower.Size

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FolkLower
variable {k n N d q : ℕ}

def weight (k : ℕ) (R : Finset ℕ) := 2^(2^k - 1 - (bits R).card)

theorem weight_bound {a : Tuple k} (ha : Good N a) (hr : rk N a = d) :
    weight k (sums a) ≤ 2^(2^d-1) := by
  have h := rank_bound ha
  rw [hr] at h
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem free_factorial (N : ℕ) (hl : d ≤ n) :
    n.factorial * N.choose (n-d) ≤ (n+1)^d * N^(n-d) := by
  calc
    _ = n.descFactorial d * ((n-d).factorial * N.choose (n-d)) := by
      rw [← mul_assoc, mul_comm (n.descFactorial d), Nat.factorial_mul_descFactorial hl]
    _ ≤ _ := Nat.mul_le_mul ((Nat.descFactorial_le_pow n d).trans
      (Nat.pow_le_pow_left (by omega) d)) (choose_pow _ _)

theorem heavy (hk : 10 ≤ n+1) (h : Fits (n+1) N) (hp : Large (n+1) N)
    (hd : 1 ≤ d) (hl : d ≤ n)
    (A : Family (n+1)) (ha : ∀ a ∈ A, Good N a) (hq : ∀ a ∈ A, q ∈ bits (sums a))
    (hr : ∀ a ∈ A, rk N a = d) :
    64*(n+1)*n.factorial * (∑ a ∈ A, weight (n+1) (sums a)) ≤ 2^(n+1)*N^n := by
  have hw : (∑ a ∈ A, weight (n+1) (sums a)) ≤ A.card * 2^(2^d) := by
    simpa using sum_le_card_nsmul A (fun a => weight (n+1) (sums a)) (2^(2^d))
      (fun a g => (weight_bound (ha a g) (hr a g)).trans (Nat.pow_le_pow_right
        (by decide) (Nat.sub_le _ _)))
  have hc := count_rank A ha hq hr
  rw [Nat.add_sub_cancel] at hc
  refine (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right _ hc))).trans ?_
  calc
    _ = 2^(n+1) * (64*(n+1)*H N*(M (n+1) N)^d * 2^(2^d)) *
        (n.factorial * N.choose (n-d)) := by ring
    _ ≤ _ := by
      refine (Nat.mul_le_mul_left _ (free_factorial N hl)).trans ?_
      have hs := rank_saving hk h hp hd hl
      rw [mul_pow] at hs
      calc
        _ = 2^(n+1) * (64*(n+1)*H N*((n+1)^d*M (n+1) N ^ d)*2^(2^d)) * N^(n-d) := by ring
        _ ≤ 2^(n+1) * N^d * N^(n-d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
        _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hl]

theorem light (hk : 10 ≤ n+1) (h : Fits (n+1) N) (hp : Large (n+1) N)
    (A : Family (n+1)) (ha : ∀ a ∈ A, Good N a) (hq : ∀ a ∈ A, q ∈ bits (sums a))
    (hr : ∀ a ∈ A, rk N a = 0) :
    4*n.factorial * (∑ a ∈ A, weight (n+1) (sums a)) ≤ 11*(2^(n+1)*N^n) := by
  have hw : (∑ a ∈ A, weight (n+1) (sums a)) ≤ A.card := by
    simpa using sum_le_card_nsmul A (fun a => weight (n+1) (sums a)) (2^(2^0-1))
      (fun a g => weight_bound (ha a g) (hr a g))
  have ht : n ≤ 2^(H (n+1)) := (Nat.le_succ _).trans
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (n+1)).le
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_left _ hw).trans (count_bit A ha hq ht))).trans ?_
  rw [← mul_assoc, ← mul_assoc 11]
  apply Nat.mul_le_mul_right
  have := middle_bound hk
  have := height hk h (large_pos hp)
  omega

theorem ordered (hk : 10 ≤ k) (h : Fits k N) (hp : Large k N)
    (A : Family k) (ha : ∀ a ∈ A, Good N a) (hq : ∀ a ∈ A, q ∈ bits (sums a)) :
    11*(k-1).factorial * (∑ a ∈ A, weight k (sums a)) ≤ 32*(2^k * N^(k-1)) := by
  obtain _|n := k
  · omega
  rw [Nat.add_sub_cancel]
  let B := fun d => A.filter fun a => rk N a = d
  let W := fun d => ∑ a ∈ B d, weight (n+1) (sums a)
  have hw : (∑ a ∈ A, weight (n+1) (sums a)) = ∑ d ∈ range (n+1), W d :=
    (sum_fiberwise_of_maps_to (g := rk N) (s := A) (t := range (n+1))
      (fun a ha' => mem_range.mpr (rank_lt (by omega) (ha a ha'))) _).symm
  have lo : 4*n.factorial * W 0 ≤ 11*(2^(n+1)*N^n) :=
    light hk h hp (B 0) (fun a g => ha a (mem_filter.mp g).1)
      (fun a g => hq a (mem_filter.mp g).1) (fun a g => (mem_filter.mp g).2)
  have hi : 64*n.factorial * (∑ d ∈ range n, W (d+1)) ≤ 2^(n+1)*N^n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [← mul_assoc, show (n+1)*(64*n.factorial) = 64*(n+1)*n.factorial by ring, mul_sum]
    calc
      _ ≤ ∑ _ ∈ range n, 2^(n+1)*N^n := by
        apply sum_le_sum
        intro d hd
        exact heavy hk h hp (Nat.succ_pos d) (mem_range.mp hd) (B (d+1))
          (fun a g => ha a (mem_filter.mp g).1) (fun a g => hq a (mem_filter.mp g).1)
          (fun a g => (mem_filter.mp g).2)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^(n+1)*N^n) (Nat.le_succ n)
  rw [hw, sum_range_succ']
  linarith only [hi,lo,Nat.zero_le (2^(n+1)*N^n)]

#print axioms weight_bound
#print axioms free_factorial
#print axioms heavy
#print axioms light
#print axioms ordered
end FolkLower
