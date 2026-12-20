module

public import Erdos531FolkmanBounds.Tower3.MomentTower

/-! The three-exponential two-colour Folkman bound from 531C and 531D. -/

@[expose] public section

open Finset

theorem folkman3 (k n : ℕ) (hk : 2 ≤ k) (hn : (fun y => 2 ^ y)^[3] (200 * k ^ 2) ≤ n) (χ : ℕ → Bool) :
    ∃ a : Fin k → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i ≤ n ∧
      ∃ c, ∀ T : Finset (Fin k), T.Nonempty → χ (∑ i ∈ T, a i) = c :=
  Folk.Moment.finite_sums hk ((Folk.Moment.tower hk).trans hn) χ

#print axioms folkman3
