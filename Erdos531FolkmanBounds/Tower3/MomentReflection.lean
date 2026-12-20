module

public import Erdos531FolkmanBounds.Tower3.MomentNoise
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


theorem signed_power (d : Noise) {X : ℤ → ℝ} (h : admissible (fun t => ↑(X t)))
    (v : ℤ) (i : ℕ) :
    d.μ.ev (fun t => (-X (v+t))^i) ≤ d.μ.ev (fun t => (X t)^i) := by
  have e := d.maximal (adm_pow h i) v
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at e
  apply (le_abs_self _).trans
  simp_rw [show ∀ t : ℤ, (-X (v+t))^i = (-1:ℝ)^i*X (v+t)^i by intro z; rw [← mul_pow,neg_one_mul]]
  rw [Law.ev_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact e

theorem ev_finsum {α : Type} (μ : Law ℤ) (S : Finset α) (f : ℤ → α → ℝ) :
    μ.ev (fun t => ∑ i ∈ S, f t i) = ∑ i ∈ S, μ.ev (fun t => f t i) := by
  simp only [Law.ev,mul_sum]
  rw [sum_comm]

theorem binomial (d : Noise) {X : ℤ → ℝ} (h : admissible (fun t => ↑(X t)))
    (v : ℤ) {b : ℝ} (hb : 0 ≤ b) (r : ℕ) :
    d.μ.ev (fun t => (-X (v+t)+b)^r) ≤ d.μ.ev (fun t => (X t+b)^r) := by
  simp only [add_pow,ev_finsum,Law.ev_right]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (signed_power d h v i) (by positivity)) (by positivity)

variable {m L : ℕ} [NeZero L] {f : ZMod L → ℝ}

def corr (g : ZMod L → ℝ) (t : ℤ) :=
  cycMean (fun z => g z * g (z+(t:ZMod L)))

theorem centred_corr (g : ZMod L → ℝ) (t : ℤ) :
    corr (fun z => g z - cycMean g) t = corr g t - (cycMean g)^2 := by
  have point (z : ZMod L) :
      (g z - cycMean g)*(g (z+t) - cycMean g) =
      g z*g (z+t) - cycMean g*g z - cycMean g*g (z+t) + (cycMean g)^2 := by ring
  unfold corr
  simp only [point]
  simp only [cyc_eq,avg_add,avg_sub,avg_mul,avg_translate,avg_const univ_nonempty]
  ring

theorem reflect_line (d : Noise) (h : Colour f) (r : ℕ) (v : ℤ) :
    d.μ.ev (fun t => (2*(cycMean f)^2-corr f (v+t))^r) ≤
    d.μ.ev (fun t => (corr f t)^r) := by
  let g := fun z => f z - cycMean f
  have bound (z) : |g z| ≤ 1 := by
    unfold g
    exact abs_le.mpr ⟨by linarith [h.mean,(h z).1],by linarith [h.mean,(h z).2]⟩
  have e := binomial d (X := corr g) (auto_adm g bound) v (sq_nonneg (cycMean f)) r
  have id (t : ℤ) : -corr g t + (cycMean f)^2 = 2*(cycMean f)^2-corr f t := by
    rw [show corr g t = _ from centred_corr f t]; ring
  have eq (t : ℤ) : corr g t + (cycMean f)^2 = corr f t := by
    rw [show corr g t = _ from centred_corr f t,sub_add_cancel]
  simpa only [id,eq] using e

theorem W_join (f : ZMod L → ℝ) (t : ℤ) (x : Tup m) :
    W f (join t x) = corr (vertices f (fun i => (x i : ZMod L))) t := by
  unfold W faceMean corr
  congr 1
  funext z
  simp only [vertices_succ,join_succ,join_zero]

theorem reflect_face (d : Noise) (h : Colour f) (r : ℕ) (v : ℤ) (x : Tup m) :
    d.μ.ev (fun t => (2*(W f x)^2-W f (join (v+t) x))^r) ≤
    d.μ.ev (fun t => (W f (join t x))^r) := by
  simp only [W_join]
  exact reflect_line d (h.vertices _) r v

#print axioms signed_power
#print axioms ev_finsum
#print axioms binomial
#print axioms centred_corr
#print axioms reflect_line
#print axioms W_join
#print axioms reflect_face
end Folk.Moment
