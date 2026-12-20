module

public import Erdos531FolkmanBounds.Tower4.Nested

/-! REPORT7 §7 lines 334–338. Induction predicate and majority case. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def CResult (k m n : ℕ) (χ : ℕ → Bool) :=
  ∃ (R : Fin m → Prog) (c : Bool),
    (∀ i, (R i).inside n) ∧ Nested k R ∧ (∀ i, n ≤ (R i).len ^ E k m) ∧
    prob k m ≤ rate R (colourInd n χ c)

def CountAt (k m : ℕ) := ∀ (n : ℕ) (χ : ℕ → Bool),
    ¬ FS k n χ → 2^(E k m ^ 2) ≤ n → CResult k m n χ

theorem majority {k : ℕ} (hk : 2 ≤ k) : CountAt k 1 := by
  intro n χ _ large
  have np : 0 < n := lt_of_lt_of_le (by positivity) large
  let P : Fin 1 → Prog := fun _ => ⟨1,1,n,by decide,by decide,np⟩
  have inside (i) : (P i).inside n := by
    intro x hx
    change x < n at hx
    change 1 + 1*x ≤ n
    omega
  have sub : domain P ⊆ successes P n χ true ∪ successes P n χ false := by
    intro x hx
    let y := (P 0).atIndex (x 0)
    have h : x ∈ successes P n χ (χ y) := by
      refine mem_filter.mpr ⟨hx,?_⟩
      intro T nt
      obtain ⟨i,hi⟩ := nt
      have e : T = {0} := by
        ext j
        have : i = j := Subsingleton.elim _ _
        have a : j = 0 := Subsingleton.elim _ _
        exact iff_of_true (this ▸ hi) (mem_singleton.mpr a)
      rw [e,sum_singleton]
      exact ⟨inside 0 _ (mem_range.mp (Fintype.mem_piFinset.mp hx 0)),rfl⟩
    cases r : χ y <;> rw [r] at h
    · exact mem_union_right _ h
    · exact mem_union_left _ h
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [domain_card] at a
  have b : ∃ c, (∏ i, (P i).len) ≤ invP k 1 * (successes P n χ c).card := by
    rw [invP]
    by_cases e : (∏ i, (P i).len) ≤ 2 * (successes P n χ true).card
    · exact ⟨true,e⟩
    exact ⟨false,by omega⟩
  obtain ⟨c,hc⟩ := b
  refine ⟨P,c,inside,?_,?_,(rate_iff hk P n χ c).mpr hc⟩
  · intro i j adj
    omega
  · intro i
    exact Nat.le_self_pow ((bigB_pos k).trans_le (E_lower hk le_rfl)).ne' _

#print axioms majority
end Folk
