module

public import Erdos531FolkmanBounds.Tower3.AlignHorizontal

/-! A correlation estimate for measures with small atoms.
The comparison will be used twice, for two edges and for four edges. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {α : Type}

def atom (M : Law α) (a : α) := M.mass (fun z => z = a)

theorem atom_nn (M : Law α) (a : α) : 0 ≤ atom M a := M.mass_nn _

theorem atom_eq (M : Law α) (a : α) :
    atom M a = if a ∈ M.supp then M.wt a else 0 := by
  unfold atom Law.mass
  by_cases h : a ∈ M.supp
  · rw [sum_eq_single_of_mem a h,ite_eq_left h,ite_eq_left rfl]
    exact fun b _ hb => ite_eq_right hb
  rw [ite_eq_right h]
  exact sum_eq_zero fun b hb => ite_eq_right (by rintro rfl; exact h hb)

theorem atom_sum (M : Law α) (U : Finset α) {f : α → ℝ} (nn : ∀ a, 0 ≤ f a) :
    ∑ a ∈ U, atom M a * f a ≤ M.ev f := by
  have sub : U.filter (fun a => a ∈ M.supp) ⊆ M.supp := fun _ h => (mem_filter.mp h).2
  simp only [atom_eq,ite_mul,zero_mul,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg sub (fun a h _ => mul_nonneg (M.nn _ h) (nn a))

theorem atom_total (M : Law α) (U : Finset α) : ∑ a ∈ U, atom M a ≤ 1 :=
  by simpa using (atom_sum M U (f := fun _ => 1) (fun _ => zero_le_one)).trans (M.ev_const zero_le_one)

theorem compare_atoms (M Q : Law α) (u : α → α) {s : ℝ} (hs : 0 ≤ s)
    (bound : ∀ a, M.mass (fun z => u z = a) ≤ s)
    (f : α → ℝ) (nn : ∀ a, 0 ≤ f a) :
    M.ev (fun z => atom Q (u z) * f (u z)) ≤ s * Q.ev f := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (atom_sum Q (M.supp.image u) nn) hs)
  unfold Law.ev
  rw [← sum_fiberwise_of_maps_to (g := u) (t := M.supp.image u)
    (fun z hz => mem_image_of_mem _ hz),mul_sum]
  apply sum_le_sum
  intro a _
  have b := bound a
  rw [Law.mass_eq] at b
  apply le_trans _ (mul_le_mul_of_nonneg_right b (mul_nonneg (atom_nn _ _) (nn a)))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun z hz => by dsimp only; rw [(mem_filter.mp hz).2])

theorem diff_atom (Q : Law Vertex) (d : Vertex) :
    atom (differences Q) d = Q.ev fun x => atom Q (x-d) := by
  unfold atom
  rw [← Law.ev_ind,differences_ev]
  apply Law.ev_congr
  intro x _
  rw [← Law.ev_ind]
  apply Law.ev_congr
  intro y _
  have e : x-y = d ↔ y = x-d := by
    constructor
    · intro h; rw [← h,sub_sub_cancel]
    · intro h; rw [h,sub_sub_cancel]
  simp [e]

theorem cross (M Q : Law Vertex) (N : ℕ) (a b : Vertex)
    (bound : ∀ x, row M x ≤ 1/N) :
    M.ev (fun z => atom Q (snap N a - snap N z) * atom Q (snap N b - snap N z)) ≤
      (1/(N:ℝ))*atom (differences Q) (snap N a - snap N b) := by
  rw [diff_atom]
  let u (z : Vertex) := snap N a - snap N z
  have h (v) : M.mass (fun z => u z = v) ≤ 1/N := by
    apply le_trans _ (bound (a.1-v.1))
    apply M.mass_mono
    intro z hz
    rw [← hz]
    change z.1 = a.1 - (a.1 - z.1)
    abel
  have e (z : Vertex) : snap N b - snap N z = u z - (snap N a - snap N b) := by
    unfold u
    abel
  simp_rw [e]
  exact compare_atoms M Q u (by positivity) h (fun y => atom Q (y-(snap N a - snap N b)))
    (fun _ => atom_nn _ _)

#print axioms atom_nn
#print axioms atom_eq
#print axioms atom_sum
#print axioms atom_total
#print axioms compare_atoms
#print axioms diff_atom
#print axioms cross
end Folk.Align
