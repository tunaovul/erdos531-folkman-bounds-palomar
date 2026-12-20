module

public import Erdos531FolkmanBounds.Tower4.Stmt

@[expose] public section

namespace Folk
theorem findSlope (restrict : RestrictGraph) (project : ProjectGraph)
    (straight : Straighten) : Section3 := by
  intro W N r tests
  obtain ⟨P, hP⟩ := restrict W N r tests
  exact straight W N r P tests hP (project W N r P tests hP)

theorem sliceGain (find : Section3) (force : ForceSlope) (gain : Section4) :
    SliceGain := by
  intro W N r Q P M t fits diam flat
  obtain ⟨a, ha⟩ := find W N r t
  exact gain W N r a Q P M t ha fits (force W N r a Q P M t ha fits diam flat)

theorem flatInduction (base : BaseFlat) (step : HigherFlat) : Lemma1 := by
  intro k d hk hd hdk
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · subst d
      exact base k hk
    · exact step k d hk (by omega) hdk (ih (by omega) (by omega))

theorem assemble (restrict : RestrictGraph) (project : ProjectGraph)
    (straight : Straighten) (gain : Section4) (force : ForceSlope)
    (recurrence : Recurrence) (lengthsOK : LengthCheck)
    (one : Recurrence → LengthCheck → BaseFlat)
    (many : SliceGain → LengthCheck → HigherFlat)
    (localize : Lemma1 → LocalInverse)
    (count : LocalInverse → Counting)
    (extract : Counting → Section7) (tower : TowerBound)
    (k n : ℕ) (hk : 2 ≤ k) (hn : (fun y => 2 ^ y)^[4] (300*k) ≤ n)
    (χ : ℕ → Bool) :
    ∃ a : Fin k → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i ≤ n ∧
      ∃ c, ∀ T : Finset (Fin k), T.Nonempty → χ (∑ i ∈ T, a i) = c := by
  have slices := sliceGain (findSlope restrict project straight) force gain
  have lemma1 := flatInduction (one recurrence lengthsOK) (many slices lengthsOK)
  exact extract (count (localize lemma1)) k n χ hk ((tower k hk).trans hn)
#print axioms assemble
end Folk
