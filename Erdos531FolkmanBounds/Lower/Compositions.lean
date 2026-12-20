module

public import Erdos531FolkmanBounds.Lower.Pivots
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N d y : ℕ}
abbrev Tuple (k : ℕ) := Fin k → ℕ
abbrev Family (k : ℕ) := Finset (Tuple k)

/-- Partial sums on a fixed set of coordinates, with the total as the largest entry. -/
theorem code (s : Support k) :
    ∃ C : Tuple k → Finset ℕ,
      (∀ a, (∀ i, 0 < a i) → C a ⊆ Icc 1 (val a s) ∧ (C a).card = s.card) ∧
      ∀ a b, (∀ i, 0 < a i) → (∀ i, 0 < b i) → C a = C b → ∀ i ∈ s, a i = b i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨C,hc,hi⟩ := ih
    have lt (a : Tuple k) (ha : ∀ i, 0 < a i) : val a s < val a (insert j s) := by
      simp [val, sum_insert hj, ha]
    have hn (a : Tuple k) (ha : ∀ i, 0 < a i) : val a (insert j s) ∉ C a :=
      fun h => (lt a ha).not_ge (mem_Icc.mp ((hc a ha).1 h)).2
    have hsub (a : Tuple k) (ha : ∀ i, 0 < a i) :
        insert (val a (insert j s)) (C a) ⊆ Icc 1 (val a (insert j s)) := by
      have := lt a ha
      rw [insert_subset_iff]
      exact ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩, (hc a ha).1.trans (Icc_subset_Icc le_rfl this.le)⟩
    refine ⟨fun a => insert (val a (insert j s)) (C a), fun a ha =>
      ⟨hsub a ha, by rw [card_insert_of_notMem (hn a ha), (hc a ha).2, card_insert_of_notMem hj]⟩, ?_⟩
    intro a b ha hb he
    dsimp only at he
    have eq : val a (insert j s) = val b (insert j s) :=
      le_antisymm (mem_Icc.mp (hsub b hb (he ▸ mem_insert_self _ _))).2
        (mem_Icc.mp (hsub a ha (he.symm ▸ mem_insert_self _ _))).2
    have e : C a = C b := by
      have hh := congrArg (fun u : Finset ℕ => u.erase (val a (insert j s))) he
      simpa [eq, erase_insert (hn b hb), erase_insert (eq ▸ hn a ha : val b (insert j s) ∉ C a)] using hh
    have h := hi a b ha hb e
    have hs : val a s = val b s := sum_congr rfl h
    intro i hi'
    rcases mem_insert.mp hi' with rfl|hm
    · unfold val at *
      rw [sum_insert hj, sum_insert hj, hs] at eq
      omega
    · exact h i hm

theorem count_free (A : Family k) (s : Support k)
    (ha : ∀ a ∈ A, Good N a)
    (hi : ∀ a ∈ A, ∀ b ∈ A, (∀ i ∈ s, a i = b i) → a = b) :
    A.card ≤ N.choose s.card := by
  obtain ⟨C,hc,hin⟩ := code s
  have h : A.card ≤ ((Icc 1 N).powersetCard s.card).card := by
    apply card_le_card_of_injOn C
    · intro a h
      obtain ⟨hs,he⟩ := hc a (ha a h).pos
      exact mem_powersetCard.mpr ⟨hs.trans (Icc_subset_Icc le_rfl
        ((sum_le_sum_of_subset (subset_univ _)).trans (ha a h).total)), he⟩
    · exact fun a h b g e => hi a h b g (hin a b (ha a h).pos (ha b g).pos e)
  simpa using h

/-- Split at a prescribed sum, omitting the last coordinate on that support. -/
theorem count_split (A : Family k) (u : Support k) (hu : u.Nonempty)
    (ha : ∀ a ∈ A, Good N a) (hy : ∀ a ∈ A, val a u = y) :
    A.card ≤ (y-1).choose (u.card-1) * (N-y).choose (k-u.card) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨C,hc,hci⟩ := code (u.erase i)
  obtain ⟨D,hd,hdi⟩ := code (univ \ u)
  have ht (a) (h : a ∈ A) : a i + val a (u.erase i) = y :=
    (add_sum_erase u a hi).trans (hy a h)
  have hh : A.card ≤ (((Icc 1 (y-1)).powersetCard (u.card-1)) ×ˢ
      ((Icc 1 (N-y)).powersetCard (k-u.card))).card := by
    apply card_le_card_of_injOn (fun a => (C a,D a))
    · intro a h
      have hp := (ha a h).pos
      have hs : val a (univ \ u) + y ≤ N := by
        rw [← hy a h]
        exact (sum_sdiff (f := a) (subset_univ u)).le.trans (ha a h).total
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨(hc a hp).1.trans (Icc_subset_Icc le_rfl
        (by have := ht a h; have := hp i; omega)), (hc a hp).2.trans (card_erase_of_mem hi)⟩,
        mem_powersetCard.mpr ⟨(hd a hp).1.trans (Icc_subset_Icc le_rfl (by omega)),
        (hd a hp).2.trans (by simp [card_sdiff_of_subset])⟩⟩
    intro a h b g e
    have hu := hci a b (ha a h).pos (ha b g).pos (congrArg Prod.fst e)
    have hv := hdi a b (ha a h).pos (ha b g).pos (congrArg Prod.snd e)
    funext j
    by_cases hji : j = i
    · subst j
      have he : val a (u.erase i) = val b (u.erase i) := sum_congr rfl hu
      have := ht a h
      have := ht b g
      omega
    by_cases hj : j ∈ u
    · exact hu j (mem_erase.mpr ⟨hji,hj⟩)
    · exact hv j (by simp [hj])
  simpa using hh

#print axioms code
#print axioms count_free
#print axioms count_split
end FolkLower
