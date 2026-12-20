module

public import Erdos531FolkmanBounds.Tower4.Offset

/-! REPORT7 §3.3, three-vertex test applied after linearisation. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem fit_mass {P : Law Vertex} {L : ℕ} {r e : ℝ} {a : Tor} {E : Finset ℤ}
    (hr : 0 < r) (sm : r ≤ 1/2^30) (al : Aligned P L r e a E)
    (herr : (L:ℝ) * config P 3 (errorAt e) ≤ r^200) :
    P.mass (fun z => z.1 ∈ box L \ E ∧ 110*e < ‖z.2 - z.1 • a‖) ≤ r^60 := by
  let I := box L \ E
  let S (h : ℤ) := core P h (h • a) (109*e)
  let bad (z : Vertex) := 110*e < ‖z.2 - z.1 • a‖
  let T (h : ℤ) := (P.supp.filter bad).filter fun z => z.1 = h
  have split : P.mass (fun z => z.1 ∈ I ∧ bad z) = ∑ h ∈ I, weigh P.wt (T h) := by
    unfold Law.mass weigh T
    rw [sum_fiberwise_eq_sum_filter (g := Prod.fst), filter_filter, sum_filter]
    apply sum_congr rfl
    intro z _
    simp only [and_comm]
  change P.mass (fun z => z.1 ∈ I ∧ bad z) ≤ _
  rw [split]
  apply le_of_mul_le_mul_left _ (show 0 < r^6/2 by positivity)
  calc
    _ = ∑ h ∈ I, r^6/2 * weigh P.wt (T h) := mul_sum _ _ _
    _ ≤ ∑ h ∈ I, qMass P L (S h) * weigh P.wt (T h) := by
      refine sum_le_sum fun h mh => mul_le_mul_of_nonneg_right
        (al.good h (mem_sdiff.mp mh).1 (mem_sdiff.mp mh).2) ?_
      exact sum_nonneg fun z hz => P.nn _ (mem_filter.mp (mem_filter.mp hz).1).1
    _ ≤ (L:ℝ) * config P 3 (errorAt e) := by
      apply pack3
      intro h _ u mu z mz
      obtain ⟨m,t⟩ := mem_filter.mp mu
      obtain ⟨n,g⟩ := mem_filter.mp mz
      obtain ⟨q,b⟩ := mem_filter.mp n
      refine ⟨m,q,g,?_⟩
      unfold bad at b
      rw [g] at b
      have k := norm_add_le (z.2 - dy u) (dy u - h • a)
      rw [sub_add_sub_cancel] at k
      linarith
    _ ≤ r^200 := herr
    _ ≤ _ := by
      have g := pow_gap hr sm (show 66 < 200 by decide)
      rw [show r^66 = r^6*r^60 by ring] at g
      linarith [pow_pos hr 200]

theorem Law.cover3 {α : Type} (P : Law α) (p q s t : α → Prop)
    (cov : ∀ z, p z → q z ∨ s z ∨ t z) :
    P.mass p ≤ P.mass q + P.mass s + P.mass t := by
  unfold Law.mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have nn := P.nn z hz
  have a : 0 ≤ if q z then P.wt z else 0 := by split <;> simp [nn]
  have b : 0 ≤ if s z then P.wt z else 0 := by split <;> simp [nn]
  have c : 0 ≤ if t z then P.wt z else 0 := by split <;> simp [nn]
  split
  · next h =>
      rcases cov z h with m|m|m
      · rw [ite_eq_left m]; linarith
      · rw [ite_eq_left m]; linarith
      · rw [ite_eq_left m]; linarith
  exact add_nonneg (add_nonneg a b) c

theorem near_high {P : Law Vertex} {L : ℕ} {r e : ℝ} {a : Tor} {E : Finset ℤ}
    (hr : 0 < r) (sm : r ≤ 1/2^30) (al : Aligned P L r e a E)
    (herr : (L:ℝ) * config P 3 (errorAt e) ≤ r^200)
    (outside : P.mass (fun z => z.1 ∉ box L \ E) ≤ 2*r^60)
    (high : Vertex → Prop) (hh : r^2/2 ≤ P.mass high) :
    r^100 ≤ P.mass fun z => ‖z.2 - z.1 • a‖ ≤ 110*e ∧ high z := by
  have q := P.cover3 high (fun z => z.1 ∉ box L \ E)
    (fun z => z.1 ∈ box L \ E ∧ 110*e < ‖z.2 - z.1 • a‖)
    (fun z => ‖z.2 - z.1 • a‖ ≤ 110*e ∧ high z)
    (by
      intro z hz
      by_cases m : z.1 ∈ box L \ E
      · rcases le_or_gt ‖z.2 - z.1 • a‖ (110*e) with t | t
        · exact Or.inr (Or.inr ⟨t,hz⟩)
        exact Or.inr (Or.inl ⟨m,t⟩)
      exact Or.inl m)
  linarith [fit_mass hr sm al herr, pow_gap hr sm (show 2 < 60 by decide),
    pow_gap hr sm (show 2 < 100 by decide), sq_nonneg r]
#print axioms near_high
end Folk
