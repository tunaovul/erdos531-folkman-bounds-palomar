module

public import Erdos531FolkmanBounds.Lower.LocalLemma
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset

open scoped Classical
noncomputable section
namespace LocalLemma
variable {I J B : Type*} {m : ℝ}

theorem factor (hm : 1 < m) {x : ℝ} (hx : 0 ≤ x) (h : m*x ≤ 1) :
    1 ≤ (1-x) * Real.exp (m*x/(m-1)) := by
  have h1 : 0 ≤ 1-x := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h1)
  have hp : 0 < m - 1 := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hx]

/-- A convenient consequence of the product criterion. A total weight of at
most 1/m per coordinate suffices for events using at most m−1 coordinates. -/
theorem product_bound (hm : 1 < m) (s : I → Finset J) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1 ∧ m*x i ≤ 1)
    (load : ∀ j (T : Finset I), (∀ i ∈ T, j ∈ s i) → m * (∑ i ∈ T, x i) ≤ 1)
    (a : I) (ha : ((s a).card : ℝ) ≤ m-1)
    (T : Finset I) (ht : ∀ i ∈ T, ¬Disjoint (s a) (s i)) :
    4 ≤ 11 * ∏ i ∈ T, (1-x i) := by
  have hs : m * (∑ i ∈ T, x i) ≤ m-1 := by
    calc
      _ ≤ m * (∑ i ∈ T, ∑ j ∈ s a, if j ∈ s i then x i else 0) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply sum_le_sum
        intro i hi
        obtain ⟨j,hj,hg⟩ := not_disjoint_iff.mp (ht i hi)
        exact le_trans (by simp [hg] : x i ≤ if j ∈ s i then x i else 0)
          (single_le_sum (f := fun j => if j ∈ s i then x i else (0:ℝ))
            (fun j _ => by split <;> simp [(hx i).1]) hj)
      _ ≤ ∑ _ ∈ s a, (1:ℝ) := by
        rw [sum_comm, mul_sum]
        apply sum_le_sum
        intro j _
        rw [← sum_filter]
        exact load j _ (fun i hi => (mem_filter.mp hi).2)
      _ ≤ _ := by simpa using ha
  have h1 : 1 ≤ (∏ i ∈ T, (1-x i)) * Real.exp (m * (∑ i ∈ T, x i) / (m-1)) := by
    rw [mul_sum, sum_div, Real.exp_sum, ← prod_mul_distrib]
    exact one_le_prod₀ fun i _ => factor hm (hx i).1 (hx i).2.2
  have h2 := Real.exp_monotone ((div_le_iff₀ (by linarith : 0 < m-1)).mpr
    (show m * (∑ i ∈ T, x i) ≤ 1 * (m-1) by simpa using hs))
  have he : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans he)
    (prod_nonneg (fun i _ => sub_nonneg.mpr (hx i).2.1.le)))
  linarith

theorem coordinate_avoidance [Fintype J] [DecidableEq J] [Fintype B] [Nonempty B] [DecidableEq I]
    (hm : 1 < m) (E : I → (J → B) → Prop) (s : I → Finset J) (x : I → ℝ)
    (dep : ∀ i, Depends (s i) (E i)) (hn : ∀ i, (s i).Nonempty)
    (size : ∀ i, ((s i).card : ℝ) ≤ m-1) (hx : ∀ i, 0 ≤ x i)
    (load : ∀ j (T : Finset I), (∀ i ∈ T, j ∈ s i) → m * (∑ i ∈ T, x i) ≤ 1)
    (prob : ∀ i, 11 * ((event (E i)).card : ℝ) ≤ 4 * x i * Fintype.card (J → B))
    (A : Finset I) : ∃ a, ∀ i ∈ A, ¬ E i a := by
  have hw (i) : 0 ≤ x i ∧ x i < 1 ∧ m*x i ≤ 1 := by
    obtain ⟨j,hj⟩ := hn i
    have h : m*x i ≤ 1 := by simpa using load j {i} (by simpa using hj)
    exact ⟨hx i,by nlinarith,h⟩
  apply asymmetric E s x dep (fun i => ⟨hx i,(hw i).2.1⟩) _ A
  intro i T _ ht
  have h := product_bound hm s x hw load i (size i) T ht
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hx i))
    (show (0:ℝ) ≤ Fintype.card (J → B) by positivity)
  linarith only [hh, prob i]

#print axioms factor
#print axioms product_bound
#print axioms coordinate_avoidance
end LocalLemma
