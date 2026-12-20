module

public import Erdos531FolkmanBounds.Tower4.Vertical

/-! A mean-square alternative to the mesh in REPORT7 §3.2 line 142.
The positive spectrum controls the mean square of any dominated sum
by the smoothed mass at the frequencies retained in that sum. -/

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Folk

variable {α : Type}
def wave (μ : Law α) (ω : α → Tor) (c : α → ℂ) (x : ℤ) :=
  ∑ a ∈ μ.supp, μ.wt a • (c a * phase (x • ω a))

theorem wave_one (μ : Law α) (ω : α → Tor) : spectrum (μ.push ω) (wave μ ω (fun _ => 1)) := by
  intro x
  rw [Law.push_sum]
  simp [wave]

theorem wave_mod (μ : Law α) (ω : α → Tor) (c : α → ℂ) (N : ℕ) (a : Tor) :
    modMean N (wave μ ω c) a =
      ∑ b ∈ μ.supp, μ.wt b • (c b * (K N (ω b-a) : ℂ)) := by
  unfold modMean av wave
  simp only [sum_mul,smul_sum,smul_mul_assoc,mul_assoc,← phase_add,← smul_add,
    ← sub_eq_add_neg]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← transform,av,mul_sum,smul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_smul_comm,smul_comm]

theorem wave_dom (μ : Law α) (ω : α → Tor) (c : α → ℂ)
    (hc : ∀ i ∈ μ.supp, ‖c i‖ ≤ 1) (N : ℕ) (a : Tor) :
    ‖modMean N (wave μ ω c) a‖ ≤ smooth (μ.push ω) N a := by
  have t := (wave_one μ ω).modMean_eq N a
  rw [wave_mod] at t
  rw [wave_mod,← Complex.ofReal_re (smooth _ _ _),← t,Complex.re_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b hb
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (μ.nn _ hb),
    Real.norm_eq_abs,abs_of_nonneg (K_nn _ _),one_mul,Complex.smul_re,smul_eq_mul,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (K_nn _ _) (hc b hb)) (μ.nn _ hb)

theorem wave_sq (μ : Law α) (ω : α → Tor) (c : α → ℂ) (N : ℕ) :
    av N (fun x => ‖wave μ ω c x‖^2) =
      (∑ b ∈ μ.supp, μ.wt b • (modMean N (wave μ ω c) (ω b) * conj (c b))).re := by
  let f := wave μ ω c
  have e (x) : ‖f x‖^2 = (f x * conj (f x)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have exp (x) : conj (f x) = ∑ b ∈ μ.supp,
      μ.wt b • (phase (x • (-ω b)) * conj (c b)) := by
    unfold f wave
    rw [map_sum]
    apply sum_congr rfl
    intro b _
    rw [smul_neg,phase_neg,Complex.real_smul,map_mul,Complex.conj_ofReal,map_mul,
      Complex.real_smul,mul_comm (conj (c b))]
  change av N (fun x => ‖f x‖^2) = _
  simp only [e]
  rw [av_re]
  congr 1
  change av N (fun x => f x * conj (f x)) =
    ∑ b ∈ μ.supp, μ.wt b • (modMean N f (ω b) * conj (c b))
  simp only [exp,av,mul_sum,smul_sum,mul_smul_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [modMean,av,sum_mul,smul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_assoc,smul_comm]

theorem wave_sq_dom (μ : Law α) (ω : α → Tor) (c : α → ℂ)
    (hc : ∀ i ∈ μ.supp, ‖c i‖ ≤ 1) {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (bound : ∀ i ∈ μ.supp, c i ≠ 0 → smooth (μ.push ω) N (ω i) ≤ t) :
    av N (fun x => ‖wave μ ω c x‖^2) ≤ t := by
  rw [wave_sq,Complex.re_sum]
  simp only [Complex.smul_re,smul_eq_mul]
  apply μ.sum_le ht
  intro i hi
  by_cases e : c i = 0
  · simpa [e] using ht
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hc i hi)).trans
    ((wave_dom μ ω c hc N (ω i)).trans (bound i hi e))
#print axioms wave_sq_dom
end Folk
