/-
`SubsetSumsMonochromatic` and `Forces` below are copied verbatim (definition bodies) from
google-deepmind/formal-conjectures pull request #8743 by liuhua3251 (open, not merged), head
commit f87a6256f9f9506ac851503c2c37daae326514de, `FormalConjectures/ErdosProblems/531.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Two bounds for Folkman numbers (Erdős #531): the statements

`Forces k N` says that every 2-colouring of the natural numbers has a set of `k` distinct
positive integers, with total at most `N`, all of whose nonempty subset sums have the same
colour. The Folkman number `F(k)` is the least such `N`.

* `upperStatement`: for every `k ≥ 2`, `Forces k (tw 3 (200 * k ^ 2))`, that is
  `F(k) ≤ 2^2^2^(200k²)`.
* `lowerStatement`: for every `k ≥ 10` and every `N` with
  `N^(k-1) ≤ k! (k-1)! 2^(2^k) / (32 · (2^k)²)`, not `Forces k N`, that is
  `F(k) > (k! (k-1)! 2^(2^k) / (32 · 4^k))^(1/(k-1))`, about `2^(2^k/(k-1))`.

`SubsetSumsMonochromatic` and `Forces` are the definitions of formal-conjectures PR #8743, moved
into the namespace `Erdos531FolkmanBounds`. They use Mathlib only. `tw h x` is a tower of `h`
twos topped by `x`.

The upper statement uses `Forces`, not `F k ≤ …` with the PR's `F k = sInf {N | Forces k N}`:
if no `N` worked, `F k` would be `0`, so `F k ≤ X` alone would be weaker. See `F_le` and `lt_F`
in `Erdos531FolkmanBounds/Proof.lean` for the two bounds in terms of `F`.

Edge cases: `k = 0` and `k = 1` are excluded from the upper bound, and `k < 10` from the lower
bound (its constants are checked from 10 on). `k - 1` is natural subtraction, harmless for
`k ≥ 10`. The colouring is of all of ℕ, but only `1, …, N` matters, since every subset sum is
positive and at most the total. `¬ Forces k N` says exactly that some colouring has no such set.
-/

@[expose] public section

namespace Erdos531FolkmanBounds

/-- Verbatim from formal-conjectures PR #8743 @ f87a6256. -/
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

/-- Verbatim from formal-conjectures PR #8743 @ f87a6256. -/
def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

/-- `tw h x` is a tower of `h` twos topped by `x`. -/
def tw (h x : ℕ) : ℕ := (fun y => 2 ^ y)^[h] x

/-- The upper bound `F(k) ≤ tw_3(200 k²)` for `k ≥ 2`. -/
def upperStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → Forces k (tw 3 (200 * k ^ 2))

/-- The lower bound `F(k) > (k! (k-1)! 2^(2^k) / (32 · 4^k))^(1/(k-1))` for `k ≥ 10`. -/
def lowerStatement : Prop :=
  ∀ k : ℕ, 10 ≤ k → ∀ N : ℕ,
    (N : ℝ) ^ (k - 1) ≤ (k.factorial * (k - 1).factorial : ℝ) * 2 ^ (2 ^ k) / (32 * (2 ^ k) ^ 2) →
      ¬ Forces k N

end Erdos531FolkmanBounds
