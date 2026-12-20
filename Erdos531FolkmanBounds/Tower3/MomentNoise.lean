module

public import Erdos531FolkmanBounds.Tower3.MomentCube

/-! Integer laws with nonnegative real Fourier transform. Cyclic laws
can be lifted by choosing any integer representatives before differencing. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

open scoped ComplexConjugate

def ftLaw (μ : Law ℤ) (b : Tor) :=
  ∑ x ∈ μ.supp, μ.wt x • phase (x • b)

structure Noise where
  μ : Law ℤ
  prob : ∑ x ∈ μ.supp, μ.wt x = 1
  pos : ∀ b, ∃ c : ℝ, 0 ≤ c ∧ ftLaw μ b = c

def diffLaw (μ : Law ℤ) : Law ℤ :=
  (μ.bindPairs fun _ => μ).push fun z => z.1 - z.2

theorem diff_mean (μ : Law ℤ) (f : ℤ → ℝ) :
    (diffLaw μ).ev f = μ.ev fun x => μ.ev fun y => f (x-y) := by
  rw [diffLaw,Law.push_ev]
  simp only [Law.ev,Law.bindPairs,sum_sigma,mul_sum,mul_assoc]

theorem diff_ft (μ : Law ℤ) (b : Tor) : ftLaw (diffLaw μ) b = ↑(‖ftLaw μ b‖^2) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold ftLaw
  rw [diffLaw,push_complex _ _ (fun z : ℤ => phase (z • b)),map_sum,sum_mul]
  simp only [Law.bindPairs,sum_sigma,sub_smul,phase_sub,mul_sum,
    Complex.real_smul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def differencesOf (μ : Law ℤ) (h : ∑ x ∈ μ.supp, μ.wt x = 1) : Noise where
  μ := diffLaw μ
  prob := by simpa [Law.ev,h] using diff_mean μ (fun _ => 1)
  pos b := ⟨_,sq_nonneg _,diff_ft μ b⟩

def triangular {H : ℕ} (hh : 0 < H) (a : ℤ) : Noise where
  μ := (triangleLaw hh).push fun x => a*x
  prob := by simpa [Law.ev,triangleLaw,D_total hh] using
    (triangleLaw hh).push_ev (fun x => a*x) (fun _ => 1)
  pos b := by
    refine ⟨K H (a • b),K_nn _ _,?_⟩
    unfold ftLaw
    rw [push_complex _ _ (fun x : ℤ => phase (x • b)),← Folk.transform]
    apply sum_congr rfl
    intro x _
    rw [mul_comm a,mul_smul]
    rfl

theorem tri_mean {H : ℕ} (hh : 0 < H) (a : ℤ) (f : ℤ → ℝ) :
    (triangular hh a).μ.ev f = av H (fun t => f (a*t)) := by
  rw [triangular,Law.push_ev]; rfl

namespace Noise
variable (d : Noise)

theorem phase_bound (b : Tor) (v : ℤ) :
    |d.μ.ev (fun t => (phase ((v+t) • b)).re)| ≤
      d.μ.ev (fun t => (phase (t • b)).re) := by
  obtain ⟨c,hc,e⟩ := d.pos b
  have eq : ∑ t ∈ d.μ.supp, d.μ.wt t • phase ((v+t) • b) = (c:ℂ) * phase (v • b) := by
    rw [← e,ftLaw,sum_mul]
    apply sum_congr rfl
    intro t _
    rw [add_smul,phase_add,mul_comm (phase _),smul_mul_assoc]
  have z := (Complex.abs_re_le_norm _).trans_eq (congrArg norm eq)
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    ← Complex.ofReal_re c,← e,ftLaw] at z
  simpa only [Law.ev,Complex.re_sum,Complex.smul_re,smul_eq_mul] using z

theorem maximal {f : ℤ → ℂ} (h : admissible f) (v : ℤ) :
    |d.μ.ev (fun t => (f (v+t)).re)| ≤ d.μ.ev (fun t => (f t).re) := by
  obtain ⟨μ,hμ⟩ := h.2
  have e (t : ℤ) : (f t).re = μ.ev (fun b => (phase (t • b)).re) := by
    rw [hμ t,Complex.re_sum]; simp only [Complex.smul_re,smul_eq_mul,Law.ev]
  simp only [e]
  rw [Law.ev_comm,Law.ev_comm d.μ μ (fun t b => (phase (t • b)).re)]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro b hb
  rw [abs_mul,abs_of_nonneg (μ.nn b hb)]
  exact mul_le_mul_of_nonneg_left (d.phase_bound b v) (μ.nn b hb)

#print axioms diff_mean
#print axioms diff_ft
#print axioms tri_mean
#print axioms phase_bound
#print axioms maximal
end Noise
end Folk.Moment
