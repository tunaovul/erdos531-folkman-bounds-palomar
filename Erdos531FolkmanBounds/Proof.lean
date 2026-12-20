module

public import Erdos531FolkmanBounds.Statement
public import Erdos531FolkmanBounds.Tower3.Folkman3
public import Erdos531FolkmanBounds.Lower.Folkman

/-!
# Two bounds for Folkman numbers (Erdős #531): the proofs

`upper_bound` derives `upperStatement` from `folkman3` (`Tower3/Folkman3.lean`, which builds on
the development in `Tower4/`), and `lower_bound` derives `lowerStatement` from `folkman_lower`
(`Lower/Folkman.lean`). Both developments state their results for injective tuples
`a : Fin k → ℕ`. The proofs below only translate between tuples and finite sets.
-/

@[expose] public section

namespace Erdos531FolkmanBounds

theorem upper_bound : upperStatement := by
  intro k hk χ
  obtain ⟨a, ha, hpos, hsum, c, hc⟩ := folkman3 k (tw 3 (200 * k ^ 2)) hk le_rfl χ
  have key : ∀ S ⊆ Finset.univ.image a, S.Nonempty → χ (∑ x ∈ S, x) = c := by
    intro S hS hne
    classical
    have hS' : S = (Finset.univ.filter (fun i => a i ∈ S)).image a := by
      ext x; constructor
      · intro hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS hx)
        exact Finset.mem_image.mpr ⟨i, by simpa using hx, rfl⟩
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        simpa using hi
    rw [hS', Finset.sum_image (fun i _ j _ h => ha h)]
    apply hc
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS hx)
    exact ⟨i, by simpa using hx⟩
  refine ⟨Finset.univ.image a, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha]; simp
  · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hpos i
  · rw [Finset.sum_image (fun i _ j _ h => ha h)]; exact hsum
  · intro S hS T hT hSn hTn; rw [key S hS hSn, key T hT hTn]

theorem lower_bound : lowerStatement := by
  intro k hk N hN hF
  obtain ⟨χ, hχ⟩ := folkman_lower k N hk hN
  obtain ⟨A, hcard, hpos, hsum, hmono⟩ := hF χ
  classical
  set a : Fin k → ℕ := fun i => A.orderEmbOfFin hcard i with ha_def
  have ha : Function.Injective a := (A.orderEmbOfFin hcard).injective
  have hmem : ∀ i, a i ∈ A := fun i => A.orderEmbOfFin_mem hcard i
  have himg : Finset.univ.image a = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hmem i
    · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin, hcard]
  have hsumA : ∑ i, a i = ∑ x ∈ A, x := by
    rw [← himg, Finset.sum_image (fun i _ j _ h => ha h)]
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  apply hχ a ha (fun i => hpos _ (hmem i)) (hsumA ▸ hsum)
  refine ⟨χ (∑ x ∈ A, x), fun T hT => ?_⟩
  have hsub : T.image a ⊆ A := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  have hTe : (T.image a).Nonempty := hT.image a
  have hT' : ∑ i ∈ T, a i = ∑ x ∈ T.image a, x :=
    (Finset.sum_image (f := fun x : ℕ => x) (s := T) (g := a) (fun i _ j _ h => ha h)).symm
  rw [hT']
  exact hmono _ hsub A le_rfl hTe hAne

/-- Verbatim from formal-conjectures PR #8743 @ f87a6256: the Folkman number. -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N | Forces k N}

/-- `F(k) ≤ tw_3(200 k²)` for `k ≥ 2`, with `F` as in formal-conjectures PR #8743. -/
theorem F_le (k : ℕ) (hk : 2 ≤ k) : F k ≤ tw 3 (200 * k ^ 2) :=
  Nat.sInf_le (upper_bound k hk)

/-- `Forces k N` is monotone in `N`. -/
theorem Forces.mono {k N M : ℕ} (h : Forces k N) (hNM : N ≤ M) : Forces k M := by
  intro χ
  obtain ⟨A, hcard, hpos, hsum, hmono⟩ := h χ
  exact ⟨A, hcard, hpos, hsum.trans hNM, hmono⟩

/-- `N < F(k)` under the hypothesis of `lowerStatement`. Here `F k` is a true minimum, because
the set `{N | Forces k N}` is nonempty by `upper_bound`. -/
theorem lt_F (k : ℕ) (hk : 10 ≤ k) (N : ℕ)
    (hN : (N : ℝ) ^ (k - 1) ≤ (k.factorial * (k - 1).factorial : ℝ) * 2 ^ (2 ^ k) / (32 * (2 ^ k) ^ 2)) :
    N < F k := by
  have hne : {M | Forces k M}.Nonempty := ⟨_, upper_bound k (by omega)⟩
  have hmem : Forces k (F k) := Nat.sInf_mem hne
  by_contra h
  exact lower_bound k hk N hN (hmem.mono (Nat.le_of_not_lt h))

end Erdos531FolkmanBounds
