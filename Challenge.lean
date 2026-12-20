module

public import Mathlib

/-!
# Two bounds for Folkman numbers (Erdős Problem #531): statements

The Folkman number `F(k)` is the least `N` such that every 2-colouring of `{1, …, N}` contains a
set of `k` distinct positive integers whose nonempty subset sums are all at most `N` and all of
one colour. Erdős Problem #531 asks to estimate `F(k)`. Write `tw_h(x)` for a tower of `h` twos
with `x` on top: `tw_0(x) = x` and `tw_{h+1}(x) = 2 ^ tw_h(x)`. In Lean this is
`(fun y => 2 ^ y)^[h] x`.

* `Erdos531.folkman_upper_bound`: for every `k ≥ 2`, every 2-colouring of ℕ has a set of `k`
  distinct positive integers with total at most `tw_3(200 k²) = 2 ^ 2 ^ 2 ^ (200 k²)` all of whose
  nonempty subset sums have the same colour. That is, `F(k) ≤ tw_3(200 k²)`.
* `Erdos531.folkman_lower_bound`: for every `k ≥ 10` and every `N` with
  `N ^ (k - 1) ≤ k! (k - 1)! 2 ^ (2 ^ k) / (32 (2 ^ k) ²)`, some 2-colouring of ℕ has no such set
  with total at most `N`. That is, `F(k) > (k! (k - 1)! 2 ^ (2 ^ k) / (32 · 4 ^ k)) ^ (1 / (k - 1))`.

## Conventions

* Only Mathlib notions are used. `f^[h]` is `Nat.iterate`, so `(fun y => 2 ^ y)^[3] x` is
  `2 ^ 2 ^ 2 ^ x`.
* A set of `k` distinct positive integers is a `Finset ℕ` of cardinality `k` with positive
  elements. "All nonempty subset sums have the same colour" is written as: any two nonempty
  subsets `S` and `T` of `A` have sums of the same colour. In both statements the proposition
  `∀ χ : ℕ → Bool, ∃ A : Finset ℕ, …` is the definition `Forces k N` of formal-conjectures pull
  request #8743 (by liuhua3251, head commit f87a6256) written out, with `N` the tower in the
  upper bound.
* The colouring `χ : ℕ → Bool` is of all of ℕ, but only the colours of `1, …, N` matter, because
  every nonempty subset sum is positive and at most the total.
* The lower bound is stated as `¬ ∀ χ, ∃ A, …`, which says exactly that some colouring has no such
  set `A`. `k - 1` is natural subtraction, harmless for `k ≥ 10`, and `(2 ^ k) ^ 2` is `4 ^ k`.
* The least number `F(k)` is not defined here. The upper bound says that the tower works, and the
  lower bound that `N` does not.
-/

@[expose] public section

namespace Erdos531

/-- **Upper bound.** `F(k) ≤ tw_3(200 k²) = 2 ^ 2 ^ 2 ^ (200 k²)`: for every `k ≥ 2` and every
2-colouring `χ` of ℕ there is a set `A` of `k` positive integers with total at most
`(fun y => 2 ^ y)^[3] (200 * k ^ 2)` all of whose nonempty subset sums have the same colour. -/
theorem folkman_upper_bound : ∀ k : ℕ, 2 ≤ k → ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧
    (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ (fun y => 2 ^ y)^[3] (200 * k ^ 2) ∧
    ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a) := by
  sorry

/-- **Lower bound.** `F(k) > (k! (k - 1)! 2 ^ (2 ^ k) / (32 · 4 ^ k)) ^ (1 / (k - 1))`: for every
`k ≥ 10` and every `N` with `N ^ (k - 1) ≤ k! (k - 1)! 2 ^ (2 ^ k) / (32 (2 ^ k) ²)`, not every
2-colouring of ℕ has such a set `A` with total at most `N`. -/
theorem folkman_lower_bound : ∀ k : ℕ, 10 ≤ k → ∀ N : ℕ,
    (N : ℝ) ^ (k - 1) ≤ (k.factorial * (k - 1).factorial : ℝ) * 2 ^ (2 ^ k) / (32 * (2 ^ k) ^ 2) →
    ¬ ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
      ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a) := by
  sorry

end Erdos531
