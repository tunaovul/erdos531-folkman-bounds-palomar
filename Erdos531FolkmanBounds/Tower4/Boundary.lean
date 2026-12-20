module

public import Erdos531FolkmanBounds.Tower4.Window

/-! REPORT7 §6 lines 300,309. Count starts using actual first points
y in [1,H] and 0-based positions in each progression. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def kept (q H Z : ℕ) := Icc 1 (H-q*(Z-1))
def goodStarts (f : ℕ → ℝ) (q H Z M n : ℕ) (u : ℝ) :=
  (kept q H Z).filter fun y => u/6 ≤ winBox f q y M n

theorem kept_iff {q H Z y : ℕ} : y ∈ kept q H Z ↔ 1 ≤ y ∧ y+q*(Z-1) ≤ H := by
  rw [kept,mem_Icc]; omega

def boundary (P q H Z : ℕ) := ({0} : Finset ℕ) ∪ Ico (H-q*Z+1) (H+1) ∪ Ico (P-q*Z) P

theorem boundary_card {P q H Z : ℕ} (hq : 0 < q) (hz : 0 < Z) :
    (boundary P q H Z).card ≤ 3*q*Z := by
  unfold boundary
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_singleton,Nat.card_Ico,Nat.card_Ico,mul_assoc]
  have := Nat.mul_pos hq hz
  omega

variable {P q H Z M n : ℕ} {u : ℝ} {f : ℕ → ℝ}
theorem good_or_boundary (supp : ∀ i, i ∉ Icc 1 H → f i = 0) (hu : 0 < u)
    (width : 1+n*(M-1) ≤ Z) {y : ℕ} (hy : y ∈ range P)
    (a : u/6 < cycBox f P q y M n) :
    y ∈ goodStarts f q H Z M n u ∪ boundary P q H Z := by
  rw [mem_union]
  by_cases b : y ∈ boundary P q H Z
  · exact Or.inr b
  simp only [boundary,mem_union,mem_singleton,mem_Ico] at b
  rw [mem_range] at hy
  have m := Nat.mul_le_mul_left q (show n*(M-1) ≤ Z by omega)
  rw [cycBox_eq _ (by omega)] at a
  have le : y ≤ H := by
    by_contra! big
    rw [winBox_outside supp big] at a
    linarith
  have t := Nat.mul_le_mul_left q (Nat.sub_le Z 1)
  exact Or.inl (mem_filter.mpr ⟨kept_iff.mpr ⟨by omega,by omega⟩,a.le⟩)

theorem good_many [NeZero P] (hf : ∀ j, |f j| ≤ 1)
    (supp : ∀ i, i ∉ Icc 1 H → f i = 0) (hu : 0 < u)
    (hq : 0 < q) (width : 1+n*(M-1) ≤ Z) (size : H ≤ P)
    (edge : 18*(q:ℝ)*Z ≤ u*H)
    (big : u/2 ≤ shortCube (liftC P f) n q M) :
    u*H/6 ≤ (goodStarts f q H Z M n u).card := by
  let A := goodStarts f q H Z M n u
  let B := boundary P q H Z
  let g y := cycBox f P q y M n
  have le (y : ℕ) (hy : y ∈ range P) : g y ≤ u/6 + (if y ∈ A ∪ B then 1 else 0) := by
    split
    · unfold g; linarith [cycBox_le hf P q y M n]
    next h =>
      rw [add_zero]
      exact le_of_not_gt (mt (good_or_boundary supp hu width hy) h)
  have bound : (∑ y ∈ range P, g y) ≤ (P:ℝ)*(u/6) + (A.card + (B.card:ℝ)) := by
    apply (sum_le_sum le).trans
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply add_le_add le_rfl
    exact_mod_cast (card_le_card (show (range P).filter (fun y => y ∈ A ∪ B) ⊆ A ∪ B from
      fun y h => (mem_filter.mp h).2)).trans (card_union_le _ _)
  have p := NeZero.pos P
  rw [cycBox_sum,avg,card_range,le_div_iff₀ (by positivity)] at big
  have cost : (B.card:ℝ) ≤ 3*q*Z := by
    exact_mod_cast boundary_card (P := P) (H := H) hq (by omega : 0 < Z)
  have t := mul_le_mul_of_nonneg_left (by exact_mod_cast size : (H:ℝ) ≤ P) hu.le
  change u*H/6 ≤ (A.card:ℝ)
  linarith [big.trans bound]
#print axioms good_many
end Folk
