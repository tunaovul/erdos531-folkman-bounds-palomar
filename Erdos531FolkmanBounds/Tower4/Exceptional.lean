module

public import Erdos531FolkmanBounds.Tower4.PlaneLoss

/-! Finite expectation and exceptional set bounds for §5.2. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk
namespace Law
variable {α β : Type} (μ : Law α)

theorem union_le (p q : α → Prop) :
    μ.mass (fun x => p x ∨ q x) ≤ μ.mass p + μ.mass q := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x h
  have := μ.nn x h
  by_cases a : p x <;> by_cases b : q x <;> simp [a,b,this]

theorem any_le (s : Finset β) (p : β → α → Prop) :
    μ.mass (fun x => ∃ b ∈ s, p b x) ≤ ∑ b ∈ s, μ.mass (p b) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert b s h ih =>
    rw [sum_insert h]
    apply le_trans _ (add_le_add le_rfl ih)
    simp only [exists_mem_insert]
    exact μ.union_le _ _

theorem markov {p : α → Prop} {f : α → ℝ} {a b : ℝ}
    (ha : 0 < a) (nn : ∀ x, 0 ≤ f x) (bad : ∀ x, p x → a ≤ f x)
    (avg : μ.ev f ≤ a*b) : μ.mass p ≤ b := by
  rw [← mul_le_mul_iff_right₀ ha,← μ.ev_ind,← μ.ev_mul]
  apply le_trans _ avg
  apply μ.ev_mono
  intro x _
  split
  · next h => rw [mul_one]; exact bad x h
  rw [mul_zero]
  exact nn _

theorem frequent {p : α → Prop} {f : α → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (u : ∀ x, f x ≤ 1) (h : ∀ x, a < f x → p x) :
    μ.ev f ≤ a + μ.mass p := by
  rw [← μ.ev_ind]
  apply le_trans _ (add_le_add (μ.ev_const ha) le_rfl)
  rw [← μ.ev_add]
  apply μ.ev_mono
  intro x _
  split
  · linarith [u x]
  next m => rw [add_zero]; exact le_of_not_gt (mt (h x) m)

end Law

theorem variance_nn {N : ℕ} (hn : 0 < N) (f : ℤ → ℂ) : 0 ≤ variance N f := by
  rw [← variance_eq hn]
  exact av_nn fun _ _ => sq_nonneg _

theorem variance_upper {N : ℕ} (hn : 0 < N) (f : ℤ → ℂ) (h : ∀ t, ‖f t‖ ≤ 1) :
    variance N f ≤ 1 := by
  apply (sub_le_self _ (sq_nonneg _)).trans
  rw [← av_const hn (1:ℝ)]
  exact av_mono fun t _ => pow_le_one₀ (norm_nonneg _) (h t)

def Plane.gap (W : Plane) (N : ℕ) := av N fun x => W.R N x - ‖W.J N x‖^2

theorem Plane.gap_le (W : Plane) {N : ℕ} (hn : 0 < N) : W.gap N ≤ 1 := by
  rw [gap,← av_const hn (1:ℝ)]
  exact av_mono fun x _ => variance_upper hn (W.W x) (W.bounded x)

theorem cardinal_tests : (univ : Finset TestKind).card = 6 := by decide
theorem cardinal_lengths (N : ℕ) (r : ℝ) : (lengths N r).card ≤ 4 := by
  unfold lengths
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))

#print axioms Law.any_le
#print axioms Law.markov
end Folk
