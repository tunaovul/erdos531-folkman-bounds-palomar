module

public import Erdos531FolkmanBounds.Tower4.Rows
public import Erdos531FolkmanBounds.Tower4.WaveFlat
public import Erdos531FolkmanBounds.Tower4.Columns

/-! REPORT7 §3.2 lines 135–142. The stronger L¹ estimate also
permits direct control of every pair mass in the central interval. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem density_close {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r)
    (hn : 0 < N) (v : Vertex) :
    ∃ a : ℝ, av (shrink N r 1000) (fun x => |density W N v x - a|) ≤ 8*r^200 := by
  have flat : variance N (wave (columnLaw W hn) colFreq (fun _ => 1)) ≤ r^(10^6:ℕ) := by
    rw [R_wave]
    exact t.flatR
  obtain ⟨a,h⟩ := wave_flat (columnLaw W hn) colFreq (colAmp v) (fun i _ => colAmp_norm v i)
    t.pos t.small t.large flat
  refine ⟨a.re,le_trans (av_mono ?_) h⟩
  intro x _
  rw [density_wave W hn,← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem rows_close {W : Plane} {N L : ℕ} {r : ℝ} {P : Law Vertex}
    (t : Tests W N r) (res : Restricted W N r P) (hn : 0 < N) (eq : shrink N r 1000 = L)
    (hl : 0 < L) :
    ∑ x ∈ box L, |row P x - total P * D L x| ≤ r^150 := by
  obtain ⟨v,dom,loss⟩ := res.anchor
  obtain ⟨a,close⟩ := density_close t hn v
  rw [eq] at close loss dom
  have row_le (x : ℤ) (hx : x ∈ box L) : row P x ≤ D L x * density W N v x := by
    apply (dom (fun z => z.1 = x)).trans
    rw [av,sum_eq_single_of_mem x hx]
    · simp [density]
    intro y _ h
    simp [h]
  have first : ∑ x ∈ box L, |row P x - a * D L x| ≤ r^160 + 8*r^200 := by
    calc
      _ ≤ ∑ x ∈ box L, ((D L x * density W N v x - row P x) +
          D L x * |density W N v x - a|) := by
        apply sum_le_sum
        intro x hx
        have h := abs_le.mp (le_refl |density W N v x - a|)
        exact abs_le.mpr (by constructor <;> linarith [row_le x hx,
          mul_le_mul_of_nonneg_left h.1 (D_nn L x),mul_le_mul_of_nonneg_left h.2 (D_nn L x)])
      _ ≤ _ := by
        rw [sum_add_distrib,sum_sub_distrib,res.total_eq hn eq]
        apply add_le_add _ close
        exact sub_le_iff_le_add'.mpr loss
  have second : |total P - a| ≤ r^160 + 8*r^200 := by
    have h := (abs_sum_le_sum_abs _ _).trans first
    rwa [sum_sub_distrib,res.total_eq hn eq,← mul_sum,D_total hl,mul_one] at h
  calc
    _ ≤ ∑ x ∈ box L, (|row P x - a*D L x| + |a-total P| * D L x) := by
      apply sum_le_sum
      intro x _
      have u := abs_add_le (row P x - a*D L x) ((a-total P)*D L x)
      rw [abs_mul,abs_of_nonneg (D_nn L x),sub_mul,sub_add_sub_cancel] at u
      exact u
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,D_total hl,mul_one,abs_sub_comm a]
      linarith [pow_gap t.pos t.small (show 150 < 160 by decide),
        pow_gap t.pos t.small (show 150 < 200 by decide),pow_pos t.pos 150]

theorem horizontal {W : Plane} {N L : ℕ} {r : ℝ} {P : Law Vertex}
    (t : Tests W N r) (res : Restricted W N r P) (hn : 0 < N) (eq : shrink N r 1000 = L)
    (hl : 0 < L) (a : Tor) :
    ‖∑ x ∈ box L, (row P x - P.mass (fun _ => True) * D L x) • phase (x • a)‖ ≤ r^150 := by
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,phase_norm,mul_one,Real.norm_eq_abs]
  exact rows_close t res hn eq hl
#print axioms horizontal
end Folk
