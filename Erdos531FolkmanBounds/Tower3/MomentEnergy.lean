module

public import Erdos531FolkmanBounds.Tower3.AlignBase

/-! The one-dimensional estimate for (16). Charge each of the two
Fourier variables its own kernel deficit, integrated against the other. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {H R T q : ℕ} {μ : Law Tor}

theorem split_kernel {u v t : ℝ} (up : 0 ≤ u) (um : u ≤ 1)
    (vp : 0 ≤ v) (vm : v ≤ 1) (tp : 0 ≤ t) (tm : t ≤ 1) :
    t ≤ u*v + (1-u)*t + (1-v)*t := by
  have h := mul_nonneg (sub_nonneg.mpr um) (sub_nonneg.mpr vm)
  linarith [mul_nonneg h tp,mul_le_of_le_one_right (mul_nonneg up vp) tm]

theorem energy (μ : Law Tor) (H : ℕ) (J : Tor → ℝ) (nn : ∀ z, 0 ≤ J z) (le : ∀ z, J z ≤ 1)
    {e : ℝ} (hp : 0 ≤ e) (small : ∀ b, (1-J b)*smooth μ H b ≤ e) :
    μ.ev (smooth μ H) ≤ (μ.ev J)^2 + 2*e := by
  let D (b c : Tor) := (1-J b)*K H (c-b)
  have cost : μ.ev (fun b => μ.ev (D b)) ≤ e := by
    apply μ.sum_le hp
    intro b _
    unfold D
    rw [Law.ev_mul]
    exact small _
  have point (b c : Tor) : K H (c-b) ≤ J b * J c + D b c + D c b := by
    have h := split_kernel (nn b) (le b) (nn c) (le c) (K_nn H (c-b)) (K_le _ _)
    unfold D
    rwa [← K_neg H (b-c),neg_sub]
  have u := μ.ev_mono fun b _ => μ.ev_mono fun c _ => point b c
  simp only [Law.ev_add,Law.ev_mul] at u
  have eq : μ.ev (fun b => J b * μ.ev J) = (μ.ev J)^2 := by
    simp_rw [mul_comm (J _) (μ.ev J)]
    rw [Law.ev_mul,sq]
  rw [eq,Law.ev_comm μ μ (fun b c => D c b)] at u
  change μ.ev (smooth μ H) ≤ _
  exact u.trans (by linarith)

theorem deficit (hh : 0 < H) (hr : 0 < R) (rt : R ≤ T)
    (ok : ∀ b, broad μ H R b → ‖q • b‖ ≤ 2/(T:ℝ)^2) (b : Tor) :
    (1-K T (q • b))*smooth μ H b ≤ 8*Align.tol R := by
  have ht := hr.trans_le rt
  have h : 0 ≤ smooth μ H b := μ.ev_nn (f := fun z => K H (z-b)) fun _ _ => K_nn _ _
  by_cases m : broad μ H R b
  · have u : smooth μ H b ≤ 1 :=
      μ.sum_le (f := fun z => K H (z-b)) zero_le_one fun _ _ => K_le _ _
    apply (mul_le_of_le_one_right (sub_nonneg.mpr (K_le _ _)) u).trans
    calc
      _ ≤ 4*T*‖q • b‖ := K_linear ht _
      _ ≤ 4*T*(2/(T:ℝ)^2) := by gcongr; exact ok b m
      _ = 8*(1/(T:ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity : (0:ℝ) < R) (by exact_mod_cast rt)) (by norm_num)
  have u := kernel_mass hh hr μ b
  have v := lt_of_not_ge m
  apply (mul_le_of_le_one_left h (sub_le_self _ (K_nn _ _))).trans
  linarith [show 0 ≤ Align.tol R by unfold Align.tol; positivity]

theorem second (hh : 0 < H) (hr : 0 < R) (rt : R ≤ T)
    {f : ℤ → ℂ} (hf : spectrum μ f)
    (ok : ∀ b, broad μ H R b → ‖q • b‖ ≤ 2/(T:ℝ)^2) :
    av H (fun t => ‖f t‖^2) ≤ (av T (fun t => f ((q:ℤ)*t))).re^2 + 16*Align.tol R := by
  rw [hf.second,(hf.dilate q).average,Complex.ofReal_re,Law.push_ev]
  apply (energy μ H (fun b => K T (q • b)) (fun _ => K_nn _ _) (fun _ => K_le _ _)
    (by unfold Align.tol; positivity) (deficit hh hr rt ok)).trans_eq
  ring

#print axioms split_kernel
#print axioms energy
#print axioms deficit
#print axioms second
end Folk.Moment
