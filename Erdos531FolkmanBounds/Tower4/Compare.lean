module

public import Erdos531FolkmanBounds.Tower4.RestrictGraph

/-! REPORT7 §4. A comparison of kernels by their variance. This allows us
to estimate the overlap of the two terms in lines 200–207. -/

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Folk

theorem phase_sq (a : Tor) : ‖phase a - 1‖^2 = 2 - 2*(phase a).re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,phase_norm]
  simp
  ring

theorem K_cont {U : ℕ} (hu : 0 < U) (a z : Tor) :
    |K U (a-z) - K U z|^2 ≤ 2*(1-K U a) := by
  have b : |K U (a-z) - K U z| ≤ av U (fun j => ‖phase (j • a)-1‖) := by
    have h := av_norm U (fun j => phase (j • (a-z)) - phase (j • (-z)))
    rw [av_sub,transform,transform,K_neg,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] at h
    apply h.trans
    apply av_mono
    intro i _
    rw [sub_eq_add_neg a z,smul_add,phase_add,show phase (i • a) * phase (i • -z) -
        phase (i • -z) = (phase (i • a)-1)*phase (i • -z) by ring,
      norm_mul,phase_norm,mul_one]
  apply (pow_le_pow_left₀ (abs_nonneg _) b 2).trans
  apply (mean_square hu _).trans
  simp only [phase_sq]
  rw [av_sub,av_const hu,av_left,av_re,transform,Complex.ofReal_re]
  linarith

def penalty (U : ℕ) (a : Tor) := K U a * (1-K U a)
theorem penalty_nn (U : ℕ) (a : Tor) : 0 ≤ penalty U a :=
  mul_nonneg (K_nn U a) (sub_nonneg.mpr (K_le U a))

theorem K_overlap {U : ℕ} (hu : 0 < U) (a z : Tor) {s : ℝ} (hs : 0 < s) :
    K U a * |K U (a-z)-K U z| ≤ s + s⁻¹ * penalty U a := by
  let d := |K U (a-z)-K U z|
  have raw : d ≤ s + s⁻¹ * (1-K U a) := by
    rw [← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ hs]
    have t : d^2 ≤ 2*(1-K U a) := K_cont hu a z
    nlinarith [sq_nonneg (d-s)]
  apply (mul_le_mul_of_nonneg_left raw (K_nn U a)).trans
  unfold penalty
  linarith [mul_le_of_le_one_left hs.le (K_le U a)]

theorem kernel_compare {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {U M p : ℕ} (hu : 0 < U) (hm : 0 < M)
    (fit : (p:ℝ)*M ≤ r^1000 * U) (a : Tor) :
    K U a + penalty U a ≤ K M (p • a) + r^490 := by
  have u : (0:ℝ) < U := by exact_mod_cast hu
  have g : 7*r^500 ≤ r^490 := by
    linarith [pow_gap hr sm (show 490 < 500 by decide),pow_pos hr 500]
  rcases le_or_gt ‖a‖ (r⁻¹^500/U) with near|far
  · have b := (abs_le.mp (K_lip hm 0 (p • a))).2
    rw [K_zero hm,zero_sub,norm_neg] at b
    have t : 7*M*‖p • a‖ ≤ 7*r^500 := by
      calc
        _ ≤ 7*M*((p:ℝ)*‖a‖) := mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity)
        _ = 7*((p:ℝ)*M)*‖a‖ := by ring
        _ ≤ 7*(r^1000*U)*(r⁻¹^500/U) := by gcongr
        _ = _ := by
          rw [inv_pow,show r^1000 = r^500*r^500 by rw [← pow_add]]
          field_simp
    unfold penalty
    nlinarith [sq_nonneg (1-K U a)]
  rw [div_lt_iff₀ u] at far
  have b := K_tail hu (by positivity : 0 < r⁻¹^500)
    (by linarith [mul_nonneg u.le (norm_nonneg a)] : r⁻¹^500 ≤ 2*U*‖a‖)
  rw [← pow_mul,inv_pow,inv_inv] at b
  unfold penalty
  linarith [sq_nonneg (K U a),K_nn M (p • a),pow_gap hr sm (show 490 < 500*2 by decide),
    pow_pos hr (500*2)]

theorem kernel_shift {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {U M p : ℕ} (hu : 0 < U) (hm : 0 < M)
    (fit : (p:ℝ)*M ≤ r^1000 * U) (a z : Tor)
    (tiny : M*‖p • z‖ ≤ r^400) :
    K U (a-z) ≤ K M (p • a) + r^390 := by
  have h := (abs_le.mp (K_lip hm (p • (a-z)) (p • a))).2
  rw [smul_sub,sub_right_comm,sub_self,zero_sub,norm_neg] at h
  linarith [kernel_compare hr sm hu hm fit (a-z),penalty_nn U (a-z),
    show K U (a-z) + penalty U (a-z) ≤ K M (p • a - p • z) + r^490 by
      rw [← smul_sub]; exact kernel_compare hr sm hu hm fit (a-z),
    pow_gap hr sm (show 390 < 400 by decide),pow_gap hr sm (show 390 < 490 by decide),
    pow_pos hr 390]

theorem kernel_both {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {U M p : ℕ} (hu : 0 < U) (hm : 0 < M)
    (fit : (p:ℝ)*M ≤ r^1000 * U) (a z : Tor)
    (tiny : M*‖p • z‖ ≤ r^400) :
    K U a + K U (a-z) ≤ K M (p • a) + K U z * K U a +
      (1+(r^150)⁻¹)*penalty U a + 2*r^150 := by
  have t := K_overlap hu a z (by positivity : 0 < r^150)
  have g := mul_le_mul_of_nonneg_left (le_abs_self (K U (a-z)-K U z)) (K_nn U a)
  have b := kernel_shift hr sm hu hm fit a z tiny
  have k := kernel_compare hr sm hu hm fit a
  have p₁ := pow_gap hr sm (show 150 < 390 by decide)
  have p₂ := pow_gap hr sm (show 150 < 490 by decide)
  have m : K U a + K U (a-z) ≤ K M (p • a) + r^390 +
      K U a*K U (a-z) + penalty U a := by
    have w : K U a ≤ K M (p • a) + r^390 := by
      linarith [penalty_nn U a,pow_gap hr sm (show 390 < 490 by decide),pow_pos hr 390]
    have h := mul_le_mul_of_nonneg_left w (K_nn U a)
    have j := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (K_le U a))
    unfold penalty
    linarith
  linarith [pow_pos hr 150]
#print axioms kernel_both
end Folk
