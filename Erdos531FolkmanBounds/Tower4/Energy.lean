module

public import Erdos531FolkmanBounds.Tower4.ProjectGraph

/-! REPORT7 §3.1 lines 102–112. The row kernel and discarded energy. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

variable {α : Type}
def Law.ev (μ : Law α) (f : α → ℝ) := ∑ a ∈ μ.supp, μ.wt a * f a

theorem Law.ev_add (μ : Law α) (f g : α → ℝ) :
    μ.ev (fun x => f x + g x) = μ.ev f + μ.ev g := by
  simp [ev,mul_add,sum_add_distrib]
theorem Law.ev_sub (μ : Law α) (f g : α → ℝ) :
    μ.ev (fun x => f x - g x) = μ.ev f - μ.ev g := by
  simp [ev,mul_sub,sum_sub_distrib]
theorem Law.ev_mul (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.ev (fun x => c * f x) = c * μ.ev f := by
  simp only [ev,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem Law.ev_mono (μ : Law α) {f g : α → ℝ} (h : ∀ a ∈ μ.supp, f a ≤ g a) :
    μ.ev f ≤ μ.ev g := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.nn _ ha)
theorem Law.ev_nn (μ : Law α) {f : α → ℝ} (h : ∀ a ∈ μ.supp, 0 ≤ f a) :
    0 ≤ μ.ev f := sum_nonneg fun a ha => mul_nonneg (μ.nn _ ha) (h a ha)
theorem Law.ev_const (μ : Law α) {t : ℝ} (ht : 0 ≤ t) : μ.ev (fun _ => t) ≤ t :=
  μ.sum_le ht fun _ _ => le_rfl
theorem Law.ev_ind (μ : Law α) (p : α → Prop) :
    μ.ev (fun a => if p a then 1 else 0) = μ.mass p := by simp [ev,mass,mul_ite]
theorem Law.mass_le_one (μ : Law α) (p : α → Prop) : μ.mass p ≤ 1 := by
  apply le_trans _ μ.total
  apply sum_le_sum
  intro a ha
  split
  · exact le_rfl
  exact μ.nn a ha

theorem Plane.B_eq (W : Plane) (N : ℕ) (z : Vertex) : W.B N z = smooth (W.μ z.1) N z.2 := by
  have h := spectrum.modMean_eq (W.rows z.1) N z.2
  simp only [modMean,smul_neg] at h
  rw [Plane.B,h,Complex.ofReal_re]
theorem Plane.B_nn (W : Plane) (N : ℕ) (z : Vertex) : 0 ≤ W.B N z := by
  rw [W.B_eq]
  exact sum_nonneg fun a ha => mul_nonneg ((W.μ _).nn a ha) (K_nn _ _)
theorem Plane.J_re (W : Plane) (N : ℕ) (x : ℤ) :
    (W.J N x).re = (W.μ x).ev (K N) := by
  have h := spectrum.modMean_eq (W.rows x) N 0
  simp only [modMean,neg_zero,smul_zero,phase_zero,mul_one,smooth,sub_zero] at h
  rw [Plane.J,h,Complex.ofReal_re]; rfl
theorem Plane.R_eq (W : Plane) {N : ℕ} (hn : 0 < N) (x : ℤ) :
    W.R N x = (W.μ x).ev (fun a => W.B N (x,a)) := by
  have h := density_wave W hn 0 x
  rw [show colAmp 0 = (fun _ => 1) by funext p; simp [colAmp], R_wave] at h
  simpa [density,Law.ev] using h.symm

def low (μ : Law Tor) (u : ℝ) := μ.mass (fun a => ‖a‖ < 2*u)
def highEnergy (W : Plane) (N : ℕ) (u : ℝ) (x : ℤ) :=
  (W.μ x).ev (fun a => if u ≤ ‖a‖ then W.B N (x,a) else 0)

theorem K_far {r : ℝ} {N : ℕ} (hr : 0 < r) (sm : r ≤ 1/2^30) (hn : 0 < N)
    {a : Tor} (far : r⁻¹^30000/N ≤ ‖a‖) : K N a ≤ r^50000 := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  rw [div_le_iff₀ n] at far
  have h := K_tail hn (by positivity : 0 < r⁻¹^30000)
    (by linarith [mul_nonneg n.le (norm_nonneg a)] : r⁻¹^30000 ≤ 2*N*‖a‖)
  rw [← pow_mul, inv_pow, inv_inv] at h
  exact h.trans (pow_le_pow_of_le_one hr.le (by linarith) (by decide))

theorem omitted (W : Plane) {N : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (x : ℤ) :
    W.R N x ≤ highEnergy W N (r⁻¹^30000/N) x + low (W.μ x) (r⁻¹^30000/N)^2 +
      r^50000 := by
  let u := r⁻¹^30000 / (N:ℝ)
  let μ := W.μ x
  have bound (a : Tor) (ha : ‖a‖ < u) : W.B N (x,a) ≤ low μ u + r^50000 := by
    rw [W.B_eq,low,← Law.ev_ind]
    have h : μ.ev (fun b => K N (b-a)) ≤
        μ.ev (fun b => (if ‖b‖ < 2*u then 1 else 0) + r^50000) := by
      apply μ.ev_mono
      intro b _
      split
      · linarith [K_le N (b-a),pow_pos hr 50000]
      next hb =>
        rw [zero_add]
        have t := norm_add_le (b-a) a
        rw [sub_add_cancel] at t
        apply K_far hr sm hn
        change u ≤ _
        linarith
    rw [Law.ev_add] at h
    exact h.trans (add_le_add le_rfl (μ.ev_const (by positivity)))
  have t : W.R N x ≤ μ.ev (fun a => (if u ≤ ‖a‖ then W.B N (x,a) else 0) +
      low μ u * (if ‖a‖ < 2*u then 1 else 0) + r^50000) := by
    rw [W.R_eq hn]
    apply μ.ev_mono
    intro a _
    by_cases m : u ≤ ‖a‖
    · rw [ite_eq_left m]
      have pos : 0 ≤ low μ u := μ.mass_nn _
      split <;> linarith [pow_pos hr 50000]
    have h := lt_of_not_ge m
    rw [ite_eq_right m,ite_eq_left (by linarith [norm_nonneg a] : ‖a‖ < 2*u),zero_add,mul_one]
    exact bound a h
  rw [Law.ev_add,Law.ev_add,Law.ev_mul,Law.ev_ind] at t
  rw [sq]
  exact t.trans (add_le_add le_rfl (μ.ev_const (by positivity)))
#print axioms omitted
end Folk
