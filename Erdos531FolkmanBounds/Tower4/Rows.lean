module

public import Erdos531FolkmanBounds.Tower4.Vertical

/-! Basic bounds on the rows of the restricted graph. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

def total (P : Law Vertex) := P.mass fun _ => True

theorem total_le (P : Law Vertex) : total P ≤ 1 := by
  simpa [total,Law.mass] using P.total
theorem Law.mass_nn {α : Type} (P : Law α) (p : α → Prop) : 0 ≤ P.mass p := by
  apply sum_nonneg
  intro z hz
  split
  · exact P.nn _ hz
  exact le_rfl
theorem row_nn (P : Law Vertex) (x : ℤ) : 0 ≤ row P x := P.mass_nn _
theorem total_nn (P : Law Vertex) : 0 ≤ total P := P.mass_nn _

theorem Restricted.rows {W : Plane} {N L : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) (eq : shrink N r 1000 = L)
    (x : ℤ) : row P x ≤ if x ∈ box L then D L x else 0 := by
  apply (res.dom hn (fun z => z.1 = x)).trans
  rw [eq,av]
  have t (j : ℤ) : (W.μ j).mass (fun _ => j = x) ≤ if j = x then 1 else 0 := by
    by_cases h : j = x
    · simpa [Law.mass,h] using (W.μ x).total
    simp [Law.mass,h]
  calc
    _ ≤ ∑ j ∈ box L, D L j * (if j = x then 1 else 0) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (t j) (D_nn _ _)
    _ = _ := by simp [mul_ite,sum_ite_eq']

theorem Restricted.rows_sum {W : Plane} {N L : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) (eq : shrink N r 1000 = L)
    (f : ℤ → ℝ) :
    ∑ z ∈ P.supp, P.wt z * f z.1 = ∑ x ∈ box L, row P x * f x := by
  let S := P.supp.filter fun z => 0 < P.wt z
  have m : ∀ z ∈ S, z.1 ∈ box L := by
    intro z hz
    obtain ⟨h,p⟩ := mem_filter.mp hz
    exact (res.point hn eq z h p).1
  have nz {z : Vertex} (hz : z ∈ P.supp) (bad : ¬0 < P.wt z) : P.wt z = 0 :=
    (le_of_not_gt bad).antisymm (P.nn _ hz)
  have aux (g : Vertex → ℝ) (zero : ∀ z, P.wt z = 0 → g z = 0) :
      ∑ z ∈ P.supp, g z = ∑ z ∈ S, g z := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro z hz
    split
    · rfl
    next h => exact zero z (nz hz h)
  rw [aux (fun z => P.wt z * f z.1) (by intro z h; simp [h]),
    ← sum_fiberwise_of_maps_to (g := Prod.fst) m]
  apply sum_congr rfl
  intro x _
  rw [row,Law.mass,aux _ (by intro z h; simp [h]),sum_filter,sum_mul]
  apply sum_congr rfl
  intro z _
  by_cases h : z.1 = x <;> simp [h]

theorem Restricted.total_eq {W : Plane} {N L : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) (eq : shrink N r 1000 = L) :
    ∑ x ∈ box L, row P x = total P := by
  simpa [total,Law.mass] using (res.rows_sum hn eq (fun _ => 1)).symm

theorem Restricted.s_lower {W : Plane} {N : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) : r^2/2 ≤ total P :=
  res.high.trans (P.mass_mono fun _ _ => trivial)
#print axioms Restricted.rows_sum
end Folk
