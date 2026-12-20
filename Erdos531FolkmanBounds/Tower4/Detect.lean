module

public import Erdos531FolkmanBounds.Tower4.WeylInverse

/-! REPORT7 §5.1 line 235. Detect a nonzero large frequency using K. -/

@[expose] public section

open Finset
namespace Folk

theorem D_zero {N : ℕ} (hn : 0 < N) : D N 0 = 1/N := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  simp [D,n.le]
  field_simp

theorem K_detect {R : ℕ} (hr : 0 < R) {a : Tor} (h : 1/(R:ℝ) < ‖a‖) :
    (8*(R:ℝ)^2)*K (R^2) a ≤ 2 := by
  have r : (0:ℝ) < R := by exact_mod_cast hr
  rw [div_lt_iff₀ r] at h
  have d := K_decay (N := R^2) (by positivity) a
  push_cast at d
  have b : 2*(R:ℝ) ≤ 2*(R:ℝ)^2*‖a‖ := by linarith [mul_le_mul_of_nonneg_left h.le r.le]
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2)
    (K_nn (R^2) a)]

theorem K_fourier (X H : ℕ) (f : ℤ → Tor) :
    ∑ x ∈ segment X, K H (f x) =
      av H (fun j => (esum (segment X) (fun x => j • f x)).re) := by
  have t (x) : K H (f x) = (av H (fun j => phase (j • f x))).re := by
    rw [transform,Complex.ofReal_re]
  simp only [t,av,Complex.re_sum,Complex.smul_re,esum,smul_eq_mul,mul_sum]
  rw [sum_comm]

theorem detect {R X : ℕ} (hr : 0 < R) (hx : 0 < X)
    (f : ℤ → Tor) (miss : ∀ x ∈ segment X, 1/(R:ℝ) < ‖f x‖) :
    ∃ j ∈ box (R^2), j ≠ 0 ∧
      (X:ℝ) ≤ ((8*R^2:ℕ):ℝ)*‖esum (segment X) (fun x => j • f x)‖ := by
  let H := R^2
  have hp : 0 < H := by unfold H; positivity
  have x : (0:ℝ) < X := by exact_mod_cast hx
  have r : (0:ℝ) < R := by exact_mod_cast hr
  let b := 8*(R:ℝ)^2
  let F (j : ℤ) := (esum (segment X) (fun x => j • f x)).re
  have upper : b * av H F ≤ 2*X := by
    change b * av H (fun j => (esum (segment X) (fun x => j • f x)).re) ≤ _
    rw [← K_fourier,mul_sum]
    apply (sum_le_sum (fun i hi => K_detect hr (miss i hi))).trans
    rw [sum_const,segment_card,nsmul_eq_mul,mul_comm]
  by_contra! bad
  have point (j : ℤ) (hj : j ∈ box H) :
      (if j = 0 then b*X else 0) ≤ b*F j + X := by
    split
    · next e =>
        subst j
        have eq : F 0 = X := by simp [F,esum,segment_card]
        rw [eq]
        linarith
    next ne =>
      have h := bad j hj ne
      push_cast at h
      let s := esum (segment X) (fun x => j • f x)
      have lower : -‖s‖ ≤ F j := (abs_le.mp (Complex.abs_re_le_norm s)).1
      have t := mul_le_mul_of_nonneg_left lower (by unfold b; positivity : 0 ≤ b)
      change b*‖s‖ < X at h
      linarith
  have lower := av_mono (N := H) point
  rw [av_add,av_left,av_const hp] at lower
  have e : av H (fun j => if j = 0 then b*X else 0) = 8*X := by
    simp only [av,smul_eq_mul,mul_ite,mul_zero,sum_ite_eq']
    rw [ite_eq_left (by simp [box]),D_zero hp]
    unfold H b
    push_cast
    field_simp
  rw [e] at lower
  linarith

theorem detected_multiple {R X w : ℕ} (hr : 0 < R) (hx : 0 < X) (hw : 0 < w)
    (θ : Tor) (miss : ∀ x ∈ segment X, 1/(R:ℝ) < ‖(x+1)^w • θ‖) :
    let D := (8*R^2)^(16^w)
    ∃ n : ℕ, 0 < n ∧ n ≤ D*(R^2*w.factorial) ∧ X*‖n • θ‖ ≤ D := by
  intro D
  obtain ⟨j,mj,nz,large⟩ := detect hr hx (fun x => (x+1)^w • θ) miss
  have p : 8 ≤ 8*R^2 := by
    have := Nat.one_le_pow 2 R hr
    omega
  have top := (((monomial w θ).shift 1).scale j)
  obtain ⟨l,lp,lb,g⟩ := weyl_inverse hw hx p top (l := 0) (u := X) (by exact fun _ h => h) large
  have pj : 0 < j.natAbs := Int.natAbs_pos.mpr nz
  rw [box,mem_Icc] at mj
  have bj : j.natAbs ≤ R^2 := by omega
  refine ⟨l*(j.natAbs*w.factorial),Nat.mul_pos lp (Nat.mul_pos pj (Nat.factorial_pos _)),
    Nat.mul_le_mul lb (Nat.mul_le_mul_right _ bj),?_⟩
  rw [mul_smul,mul_smul,smul_comm l,← natCast_zsmul]
  rw [smul_comm l] at g
  rcases le_total 0 j with h|h
  · rw [Int.natCast_natAbs,abs_of_nonneg h]
    exact g
  rw [Int.natCast_natAbs,abs_of_nonpos h,neg_smul,norm_neg]
  exact g
#print axioms detected_multiple
end Folk
