module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The asymmetric Lovász local lemma for finite product spaces with uniform marginals. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace LocalLemma
variable {Ω I J B : Type*}

def event [Fintype Ω] (P : Ω → Prop) := univ.filter P

def Depends (s : Finset J) (P : (J → B) → Prop) :=
  ∀ a b, (∀ j ∈ s, a j = b j) → (P a ↔ P b)

theorem independent [Fintype J] [DecidableEq J] [Fintype B] (s : Finset J) {P Q : (J → B) → Prop}
    (hp : Depends s P) (hq : ∀ a b, (∀ j ∉ s, a j = b j) → (Q a ↔ Q b)) :
    (event (fun a => P a ∧ Q a)).card * Fintype.card (J → B) =
    (event P).card * (event Q).card := by
  let mix := fun (a b : J → B) j => if j ∈ s then a j else b j
  have p (a b) : P (mix a b) ↔ P a := hp _ _ (by intro j h; simp [mix,h])
  have q (a b) : Q (mix a b) ↔ Q b := hq _ _ (by intro j h; simp [mix,h])
  rw [← card_univ, ← card_product, ← card_product]
  apply card_bij' (fun z _ => (mix z.1 z.2, mix z.2 z.1))
    (fun z _ => (mix z.1 z.2, mix z.2 z.1))
  · simp [event, p, q]
  · simp [event, p, q]
  all_goals
    intro z _
    ext j <;> simp [mix] <;> split <;> rfl

def avoid (E : I → Ω → Prop) (S : Finset I) (a : Ω) := ∀ i ∈ S, ¬ E i a

def count [Fintype Ω] (E : I → Ω → Prop) (S : Finset I) : ℝ :=
  (event (avoid E S)).card

variable [DecidableEq I]

theorem chain (f : Finset I → ℝ) (x : I → ℝ) (hx : ∀ i, x i < 1)
    (S : Finset I)
    (h : ∀ T, T ⊂ S → ∀ i ∉ T, (1 - x i) * f T ≤ f (insert i T))
    (U : Finset I) (hu : U ⊆ S) :
    (∏ i ∈ S \ U, (1 - x i)) * f U ≤ f S := by
  suffices ∀ D : Finset I, D ⊆ S \ U →
      (∏ i ∈ D, (1 - x i)) * f U ≤ f (D ∪ U) by
    simpa [sdiff_union_of_subset hu] using this _ (Subset.refl (S \ U))
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    intro hd
    have hin := mem_sdiff.mp (hd (mem_insert_self i D))
    have sub := (insert_subset_iff.mp hd).2
    have hn : i ∉ D ∪ U := by simp [hi, hin.2]
    have ht : D ∪ U ⊂ S :=
      ⟨union_subset (sub.trans sdiff_subset) hu, fun hh => hn (hh hin.1)⟩
    rw [prod_insert hi, mul_assoc, insert_union]
    exact (mul_le_mul_of_nonneg_left (ih sub) (sub_nonneg.mpr (hx i).le)).trans
      (h _ ht i hn)

/-- Product criterion. The bound is tested on every subfamily of neighbours,
equivalently just on the entire neighbourhood when all weights are nonnegative. -/
theorem asymmetric [Fintype J] [DecidableEq J] [Fintype B] [Nonempty B]
    (E : I → (J → B) → Prop) (s : I → Finset J) (x : I → ℝ)
    (dep : ∀ i, Depends (s i) (E i)) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (crit : ∀ i (T : Finset I), i ∉ T → (∀ j ∈ T, ¬Disjoint (s i) (s j)) →
      ((event (E i)).card : ℝ) ≤ x i * (∏ j ∈ T, (1 - x j)) * Fintype.card (J → B))
    (A : Finset I) : ∃ a, ∀ i ∈ A, ¬ E i a := by
  have step (S : Finset I) : ∀ i ∉ S, (1 - x i) * count E S ≤ count E (insert i S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro i hi
      let U := S.filter fun j => Disjoint (s i) (s j)
      have sub : U ⊆ S := filter_subset _ _
      have hc := chain (count E) x (fun j => (hx j).2) S ih U sub
      have hind := independent (s i) (P := E i) (Q := avoid E U) (dep i) (by
        intro a b hab
        unfold avoid
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        exact not_congr (dep j a b fun l hl =>
          hab l (fun he => disjoint_left.mp (mem_filter.mp hj).2 he hl)))
      have he := crit i (S \ U) (fun h => hi (mem_sdiff.mp h).1) (by
        intro j hj hd
        exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, hd⟩))
      let D := fun T => event (fun a => E i a ∧ avoid E T a)
      have hd : (D S).card ≤ (D U).card := card_le_card (by
        simp only [D, event, subset_iff, mem_filter, mem_univ, true_and]
        exact fun _ h => ⟨h.1, fun j hj => h.2 j (sub hj)⟩)
      have hdu : ((D U).card : ℝ) ≤ x i * count E S := by
        apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Fintype.card (J → B) by positivity)
        have eq : ((D U).card : ℝ) * Fintype.card (J → B) =
            ((event (E i)).card : ℝ) * count E U := by
          unfold count D
          exact_mod_cast hind
        rw [eq]
        refine (mul_le_mul_of_nonneg_right he (show 0 ≤ count E U by unfold count; positivity)).trans ?_
        rw [mul_right_comm, mul_assoc (x i) (∏ j ∈ S \ U, (1 - x j))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (hx i).1) (by positivity)
      have part : ((D S).card : ℝ) + count E (insert i S) = count E S := by
        unfold count
        exact_mod_cast (show (D S).card + (event (avoid E (insert i S))).card =
            (event (avoid E S)).card by
          simpa [D, event, filter_filter, show ∀ T, avoid E T = fun a => ∀ i ∈ T, ¬ E i a from fun _ => rfl, and_comm] using
            card_filter_add_card_filter_not (s := event (avoid E S)) (E i))
      linarith [show ((D S).card : ℝ) ≤ (D U).card by exact_mod_cast hd]
  have ha := chain (count E) x (fun i => (hx i).2) A (fun S _ => step S) ∅ (empty_subset _)
  have hc0 : 0 < count E ∅ := by
    rw [count, event, show avoid E ∅ = fun _ => True by ext; simp [avoid]]
    simp
    exact Fintype.card_pos
  have hp : 0 < count E A := lt_of_lt_of_le
    (mul_pos (prod_pos fun i _ => sub_pos.mpr (hx i).2) hc0) ha
  unfold count at hp
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (event (avoid E A)).card by exact_mod_cast hp)
  exact ⟨a, (mem_filter.mp ha).2⟩

#print axioms independent
#print axioms chain
#print axioms asymmetric
end LocalLemma
