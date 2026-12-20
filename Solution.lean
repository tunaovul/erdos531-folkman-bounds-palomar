module

public import Erdos531FolkmanBounds

/-!
# Two bounds for Folkman numbers (Erdős Problem #531): proofs

The proof development is in `Erdos531FolkmanBounds/`. Each theorem below has the same statement
as in `Challenge.lean` and is proved by a theorem of the development:

* `folkman_upper_bound` by `Erdos531FolkmanBounds.upper_bound`
  (`Erdos531FolkmanBounds/Proof.lean`), which derives it from `folkman3`
  (`Erdos531FolkmanBounds/Tower3/Folkman3.lean`),
* `folkman_lower_bound` by `Erdos531FolkmanBounds.lower_bound` (same file), which derives it
  from `folkman_lower` (`Erdos531FolkmanBounds/Lower/Folkman.lean`).

The development states the two bounds as `upperStatement` and `lowerStatement`
(`Erdos531FolkmanBounds/Statement.lean`), with the definitions `SubsetSumsMonochromatic` and
`Forces` of formal-conjectures pull request #8743 and `tw h x := (fun y => 2 ^ y)^[h] x`. The
statements below write these definitions out, and the definitions unfold to them.

Comparator checks that each theorem has the same type here as in `Challenge.lean` and that the
proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

public section

namespace Erdos531

/-- Upper bound. See `Challenge.lean`. -/
theorem folkman_upper_bound : ∀ k : ℕ, 2 ≤ k → ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧
    (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ (fun y => 2 ^ y)^[3] (200 * k ^ 2) ∧
    ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a) :=
  Erdos531FolkmanBounds.upper_bound

/-- Lower bound. See `Challenge.lean`. -/
theorem folkman_lower_bound : ∀ k : ℕ, 10 ≤ k → ∀ N : ℕ,
    (N : ℝ) ^ (k - 1) ≤ (k.factorial * (k - 1).factorial : ℝ) * 2 ^ (2 ^ k) / (32 * (2 ^ k) ^ 2) →
    ¬ ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
      ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a) :=
  Erdos531FolkmanBounds.lower_bound

end Erdos531
