module

public import Erdos531FolkmanBounds.Tower4.Arcs

/-! REPORT7 §3.2 lines 131–133, the vertical error estimate. -/

@[expose] public section

open Finset
open scoped Classical
namespace Folk

theorem vertical_cost {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {n : ℕ} (h : n ≤ 5) :
    (3*r⁻¹^1000)^n * (r⁻¹^6600 * (201*r^15000)) ≤ r^200 := by
  have u : 1 ≤ r⁻¹^1000 := by
    apply one_le_pow₀
    rw [one_le_inv₀ hr]
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show 1 ≤ 3*r⁻¹^1000 by linarith) h) (by positivity))
  have eq : (3*r⁻¹^1000)^5 * (r⁻¹^6600 * (201*r^15000)) = 48843 * r^3400 := by
    calc
      _ = 48843 * ((r^11600)⁻¹ * r^15000) := by
        rw [← inv_pow]
        ring
      _ = _ := by
        rw [show r^15000 = r^11600 * r^3400 by rw [← pow_add],
          inv_mul_cancel_left₀ (by positivity)]
  rw [eq]
  linarith [pow_gap hr sm (show 200 < 3400 by decide),pow_pos hr 3400]

theorem vertical_config {W : Plane} {N : ℕ} {r : ℝ} {P : Law Vertex}
    (t : Tests W N r) (res : Restricted W N r P)
    (n : ℕ) (m : n+1 ∈ ({3,4,6} : Finset ℕ)) :
    (shrink N r 1000:ℝ) * config P (n+1) (errorAt (r⁻¹^8100/N)) ≤ r^200 := by
  have hr := t.pos
  have sm := t.small
  have hh : 0 < n ∧ n ≤ 5 := by simp at m; omega
  obtain ⟨hl,_,fit,cost⟩ := scale_bounds hr sm (show 0 < 1000 by decide)
    (show 1000 < 10^8 by decide) t.large
  have hn : 0 < N := by omega
  obtain ⟨A,hA,cover⟩ := res.cover _ m
  let q (z : Tor) := r⁻¹^8100/N < ‖z‖ ∧ ∃ a ∈ A, ‖z-a‖ ≤ 6/N
  have hc : 0 ≤ 3*r⁻¹^1000 := by positivity
  have trans := transfer res hn hl (by omega) rfl hc (fun _ h => D_comp hl fit cost h)
    hh.1 0 q
  have bound := covered_arcs (block_spectrum W hn hh.1 0) hn hr sm (t.flatC _ m) A
  apply le_trans _ (vertical_cost hr sm hh.2)
  apply le_trans _ (trans.trans (mul_le_mul_of_nonneg_left
    (bound.trans (mul_le_mul_of_nonneg_right hA (by positivity))) (pow_nonneg hc n)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro z hz
  have mem := Fintype.mem_piFinset.mp hz
  have nn : 0 ≤ ∏ i, P.wt (z i) := prod_nonneg fun i _ => P.nn _ (mem i)
  split
  · next h =>
      have a := cover z mem h.1
      rw [ite_eq_left (show (signedSum z).1 = 0 ∧ q (signedSum z).2 from ⟨h.1,h.2,a⟩)]
  split
  · exact nn
  exact le_rfl

theorem vertical {W : Plane} {N : ℕ} {r : ℝ} {P : Law Vertex}
    (t : Tests W N r) (res : Restricted W N r P) :
    ∀ m ∈ ({3,4,6} : Finset ℕ),
      (shrink N r 1000:ℝ) * (∑ z ∈ Fintype.piFinset (fun _ : Fin m => P.supp),
        if (signedSum z).1 = 0 ∧ r⁻¹^8100/N < ‖(signedSum z).2‖
          then ∏ i, P.wt (z i) else 0) ≤ r^200 := by
  rintro (_|n) m
  · simp at m
  apply le_trans _ (vertical_config t res n m)
  apply le_of_eq
  unfold config tuples
  congr 1
  apply sum_congr rfl
  intro z _
  unfold errorAt
  split <;> simp_all only
#print axioms vertical
end Folk
