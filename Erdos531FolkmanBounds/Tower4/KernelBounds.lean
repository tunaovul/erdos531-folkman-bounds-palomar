module

public import Erdos531FolkmanBounds.Tower4.Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! REPORT7 §2 line 37. -/

@[expose] public section

open Real Finset
namespace Folk

theorem phase_bounds (a : Tor) : 4*‖a‖ ≤ ‖phase a - 1‖ ∧ ‖phase a - 1‖ ≤ 7*‖a‖ := by
  obtain ⟨x,hx,nx⟩ := shortLift a
  have half : |x| ≤ 1/2 := by
    rw [nx]
    simpa using (AddCircle.norm_le_half_period 1 (x := a) one_ne_zero)
  rw [← hx] at nx ⊢
  rw [← nx,phase,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,
    mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num), show 2*π*x/2 = π*x by ring]
  have h : |π*x| ≤ π/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left half Real.pi_pos.le]
  have t := Real.mul_abs_le_abs_sin h
  have u := Real.abs_sin_le_abs (x := π*x)
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne'] at t
  rw [abs_mul,abs_of_pos Real.pi_pos] at u
  constructor <;> linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (abs_nonneg x)]

theorem phase_lip (a b : Tor) : ‖phase a - phase b‖ ≤ 7*‖a-b‖ := by
  have h := (phase_bounds (a-b)).2
  rw [show phase a - phase b = (phase (a-b)-1)*phase b by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel],norm_mul,phase_norm,mul_one]
  exact h

theorem K_decay {N : ℕ} (hn : 0 < N) (a : Tor) :
    (2*(N:ℝ)*‖a‖)^2 * K N a ≤ 1 := by
  have pos : (0:ℝ) < N := by exact_mod_cast hn
  have h := norm_sub_le (phase ((N:ℤ) • a)) 1
  rw [← geom_diff,norm_mul,phase_norm,norm_one] at h
  have b : 2*‖a‖ * ‖geom N a‖ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left (phase_bounds a).1 (norm_nonneg (geom N a))]
  have b' := pow_le_pow_left₀ (by positivity) b 2
  rw [K,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right b' (sq_nonneg (N:ℝ)) |>.trans_eq
    (by rw [one_pow]))
  apply le_of_eq
  ring

theorem K_tail {N : ℕ} (hn : 0 < N) {a : Tor} {t : ℝ}
    (ht : 0 < t) (far : t ≤ 2*N*‖a‖) : K N a ≤ (t^2)⁻¹ := by
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le far 2) (K_nn N a)).trans
    (K_decay hn a)

theorem av_norm_bound {N : ℕ} (hn : 0 < N) {f : ℤ → ℂ} {t : ℝ}
    (bound : ∀ j ∈ box N, ‖f j‖ ≤ t) : ‖av N f‖ ≤ t := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ box N, D N j * t := by
      apply sum_le_sum
      intro j hj
      rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (D_nn _ _)]
      exact mul_le_mul_of_nonneg_left (bound j hj) (D_nn _ _)
    _ = _ := by rw [← sum_mul,D_total hn,one_mul]

theorem phase_scale {N : ℕ} {j : ℤ} (hj : j ∈ box N) (a b : Tor) :
    ‖phase (j • a) - phase (j • b)‖ ≤ 7*N*‖a-b‖ := by
  have h : |(j:ℝ)| ≤ N := by rw [abs_le]; rw [box,mem_Icc] at hj; exact_mod_cast hj
  apply (phase_lip _ _).trans
  rw [← smul_sub,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem K_lip {N : ℕ} (hn : 0 < N) (a b : Tor) :
    |K N a - K N b| ≤ 7*N*‖a-b‖ := by
  have t := av_norm_bound hn (f := fun j => phase (j • a) - phase (j • b))
    (fun _ hj => phase_scale hj a b)
  simp only [av,smul_sub,sum_sub_distrib] at t
  change ‖av N (fun j => phase (j • a)) - av N (fun j => phase (j • b))‖ ≤ _ at t
  rwa [transform,transform,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at t

theorem K_close {N : ℕ} (hn : 0 < N) {a : Tor} (ha : ‖a‖ ≤ 1/(16*N)) : 1/2 ≤ K N a := by
  have h := (abs_le.mp (K_lip hn 0 a)).2
  rw [K_zero hn,zero_sub,norm_neg] at h
  have p : (0:ℝ) < N := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)] at ha
  linarith
#print axioms K_lip
#print axioms K_decay
end Folk
