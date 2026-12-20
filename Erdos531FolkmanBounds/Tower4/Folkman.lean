module

public import Erdos531FolkmanBounds.Tower4.Counting

/-! REPORT7 §7, final bound. The counting induction, distinctness
and numerical tower comparison have all been discharged. -/

@[expose] public section

open Finset Folk

theorem folkman (k n : ℕ) (hk : 2 ≤ k) (hn : (fun y => 2 ^ y)^[4] (300 * k) ≤ n) (χ : ℕ → Bool) :
    ∃ a : Fin k → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i ≤ n ∧
      ∃ c, ∀ T : Finset (Fin k), T.Nonempty → χ (∑ i ∈ T, a i) = c :=
  section7 k n χ hk ((towerBound k hk).trans hn)

#print axioms restrictGraph
#print axioms projectGraph
#print axioms straighten
#print axioms section3
#print axioms forceSlope
#print axioms section4
#print axioms slice_gain
#print axioms recurrence
#print axioms lengthCheck
#print axioms baseFlat
#print axioms higherFlat
#print axioms lemma1
#print axioms localInverse
#print axioms counting
#print axioms section7
#print axioms towerBound
#print axioms folkman
