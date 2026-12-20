module

public import Erdos531FolkmanBounds.Tower4.KernelBounds

/-! REPORT7 §3.1–2, variance, deviations, and modulated means. -/

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Folk

theorem av_sub {V : Type} [AddCommGroup V] [Module ℝ V] (N : ℕ) (f g : ℤ → V) :
    av N (fun i => f i - g i) = av N f - av N g := by
  simp [av,smul_sub,sum_sub_distrib]
theorem av_add {V : Type} [AddCommGroup V] [Module ℝ V] (N : ℕ) (f g : ℤ → V) :
    av N (fun i => f i + g i) = av N f + av N g := by
  simp [av,smul_add,sum_add_distrib]
theorem av_const {V : Type} [AddCommGroup V] [Module ℝ V] {N : ℕ} (hn : 0 < N) (c : V) :
    av N (fun _ => c) = c := by rw [av,← sum_smul,D_total hn,one_smul]
theorem av_left {N : ℕ} (a : ℝ) (f : ℤ → ℝ) :
    av N (fun i => a * f i) = a * av N f := by
  simp only [av,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem av_mul {N : ℕ} (f : ℤ → ℂ) (a : ℂ) :
    av N (fun i => f i * a) = av N f * a := by
  simp [av,sum_mul,mul_assoc]
theorem av_re {N : ℕ} (f : ℤ → ℂ) : av N (fun i => (f i).re) = (av N f).re := by
  simp [av,Complex.re_sum]
theorem av_nn {N : ℕ} {f : ℤ → ℝ} (h : ∀ i ∈ box N, 0 ≤ f i) : 0 ≤ av N f :=
  sum_nonneg fun i hi => mul_nonneg (D_nn _ _) (h i hi)
theorem av_mono {N : ℕ} {f g : ℤ → ℝ} (h : ∀ i ∈ box N, f i ≤ g i) :
    av N f ≤ av N g := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (D_nn _ _)
theorem av_norm (N : ℕ) (f : ℤ → ℂ) : ‖av N f‖ ≤ av N (fun i => ‖f i‖) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (D_nn _ _),smul_eq_mul]

theorem mean_square {N : ℕ} (hn : 0 < N) (f : ℤ → ℝ) :
    (av N f)^2 ≤ av N (fun x => (f x)^2) := by
  have t := av_nn (N := N) (f := fun i => (f i)^2 + (av N f)^2 - 2*av N f*f i)
    (fun i _ => by nlinarith [sq_nonneg (f i-av N f)])
  rw [av_sub,av_add,av_const hn,av_left] at t
  linarith

theorem variance_eq {N : ℕ} (hn : 0 < N) (f : ℤ → ℂ) :
    av N (fun j => ‖f j - av N f‖^2) = variance N f := by
  have h (j : ℤ) : ‖f j - av N f‖^2 =
      ‖f j‖^2 + ‖av N f‖^2 - 2*(f j * conj (av N f)).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  simp only [h]
  rw [av_sub,av_add,av_const hn,av_left,av_re,av_mul,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq,variance]
  ring

theorem deviation {N : ℕ} (hn : 0 < N) {f : ℤ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (flat : variance N f ≤ t^2) : av N (fun j => ‖f j - av N f‖) ≤ t := by
  have h := mean_square hn (fun j => ‖f j - av N f‖)
  rw [variance_eq hn] at h
  exact le_of_sq_le_sq (h.trans flat) ht

def modMean (N : ℕ) (f : ℤ → ℂ) (a : Tor) :=
  av N (fun j => f j * phase (j • (-a)))

theorem modulation {N : ℕ} (hn : 0 < N) {f : ℤ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (flat : variance N f ≤ t^2) (a : Tor) :
    ‖modMean N f a - (K N a : ℂ) * av N f‖ ≤ t := by
  have eq : modMean N f a - (K N a : ℂ) * av N f =
      av N (fun j => (f j - av N f) * phase (j • (-a))) := by
    simp only [sub_mul]
    rw [av_sub,modMean,show (fun j => av N f * phase (j • (-a))) =
      (fun j => phase (j • (-a)) * av N f) from funext fun j => mul_comm _ _,
      av_mul,transform,K_neg]
  rw [eq]
  apply (av_norm _ _).trans
  simpa only [norm_mul,phase_norm,mul_one] using
    (show av N (fun j => ‖f j - av N f‖) ≤ t from deviation hn ht flat)

theorem Law.sum_le {α : Type} (μ : Law α) {f : α → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ μ.supp, f a ≤ t) : (∑ a ∈ μ.supp, μ.wt a * f a) ≤ t := by
  calc
    _ ≤ ∑ a ∈ μ.supp, μ.wt a * t := sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (h a ha) (μ.nn a ha)
    _ ≤ t := by rw [← sum_mul]; exact mul_le_of_le_one_left ht μ.total

theorem spectrum.bound {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f) (x : ℤ) : ‖f x‖ ≤ 1 := by
  rw [hf x]
  apply (norm_sum_le _ _).trans
  apply le_trans _ μ.total
  exact sum_le_sum fun a ha => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (μ.nn a ha),phase_norm,mul_one]

def smooth (μ : Law Tor) (N : ℕ) (a : Tor) :=
  ∑ b ∈ μ.supp, μ.wt b * K N (b-a)

theorem spectrum.modMean_eq {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f)
    (N : ℕ) (a : Tor) : modMean N f a = (smooth μ N a : ℂ) := by
  unfold modMean av smooth
  unfold spectrum at hf
  simp only [hf,sum_mul,smul_sum,smul_mul_assoc,← phase_add,
    ← smul_add,← sub_eq_add_neg]
  rw [sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro b _
  rw [Complex.ofReal_mul,← transform,← Complex.real_smul,av,smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem spectrum.smooth_le {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f)
    {N : ℕ} (hn : 0 < N) {t : ℝ} (ht : 0 ≤ t) (flat : variance N f ≤ t^2) (a : Tor) :
    smooth μ N a ≤ K N a + t := by
  have h := modulation hn ht flat a
  have m := av_norm_bound hn (f := f) (fun j _ => hf.bound j)
  have u := norm_add_le (modMean N f a - (K N a : ℂ) * av N f) ((K N a : ℂ)*av N f)
  rw [sub_add_cancel] at u
  apply le_trans _ (u.trans _)
  · rw [hf.modMean_eq,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (K_nn _ _),add_comm (K N a)]
  exact add_le_add h (mul_le_of_le_one_right (K_nn _ _) m)
#print axioms spectrum.smooth_le
end Folk
