module

public import Erdos531FolkmanBounds.Tower4.HigherFlat
public import Mathlib.Analysis.Fourier.ZMod

/-! REPORT7 §6 line 277. Spectrum of a real autocorrelation over Z/P. -/

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Folk

variable {P : ℕ} [NeZero P]
def cycMean (f : ZMod P → ℝ) := (∑ z, f z) / P
def auto (f : ZMod P → ℝ) (t : ℤ) : ℂ :=
  cycMean (fun z => f z * f (z+(t:ZMod P)))
def ft (f : ZMod P → ℝ) : ZMod P → ℂ := ZMod.dft (fun z => (f z : ℂ))
def coeff (f : ZMod P → ℝ) (a : ZMod P) := ‖ft f a‖^2 / (P:ℝ)^2

theorem fourier_back (f : ZMod P → ℝ) (z : ZMod P) :
    (P:ℂ)*f z = ∑ a, phase (ZMod.toAddCircle (a*z)) * ft f a := by
  have e := congrFun (ZMod.dft_dft (fun j => (f j : ℂ))) (-z)
  simp only [ZMod.dft_apply,neg_neg,mul_neg,smul_eq_mul] at e
  exact e.symm

theorem fourier_conj (f : ZMod P → ℝ) (a : ZMod P) :
    conj (ft f a) = ∑ z, phase (ZMod.toAddCircle (a*z)) * f z := by
  have e : ft f a = ∑ z, phase (ZMod.toAddCircle (-(z*a))) * f z := rfl
  rw [e,map_sum]
  exact sum_congr rfl fun z _ => by
    rw [map_mul,Complex.conj_ofReal,map_neg,phase_neg,starRingEnd_self_apply,mul_comm z]

theorem auto_expand (f : ZMod P → ℝ) (t : ℤ) :
    auto f t = ∑ a, coeff f a • phase (t • ZMod.toAddCircle a) := by
  have hp : (P:ℂ) ≠ 0 := NeZero.ne _
  have m (z a : ZMod P) :
      phase (ZMod.toAddCircle (a * (z+(t:ZMod P)))) =
      phase (ZMod.toAddCircle (a*z)) * phase (t • ZMod.toAddCircle a) := by
    rw [mul_add,map_add,phase_add,← map_zsmul,zsmul_eq_mul,mul_comm a (t : ZMod P)]
  have eq : auto f t * (P:ℂ)^2 = ∑ z, (f z : ℂ) * ((P:ℂ)*f (z+(t:ZMod P))) := by
    simp only [auto,cycMean,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [div_mul_eq_mul_div,div_eq_iff hp,sum_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  apply mul_right_cancel₀ (pow_ne_zero 2 hp)
  rw [eq,sum_mul]
  simp only [fourier_back,m,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have e : (↑(coeff f a) : ℂ) * (P:ℂ)^2 = ft f a * conj (ft f a) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,coeff,Complex.ofReal_div]
    simp only [Complex.ofReal_pow,Complex.ofReal_natCast,div_mul_cancel₀ _ (pow_ne_zero _ hp)]
  rw [Complex.real_smul,mul_right_comm (↑(coeff f a) : ℂ),e,fourier_conj,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem auto_adm (f : ZMod P → ℝ) (h : ∀ z, |f z| ≤ 1) : admissible (auto f) := by
  have pp : 0 < P := NeZero.pos _
  have total : ∑ a, coeff f a ≤ 1 := by
    have t := congrArg Complex.re (auto_expand f 0)
    simp only [auto,Int.cast_zero,add_zero,Complex.ofReal_re,zero_smul,phase_zero,
      Complex.re_sum,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one] at t
    rw [← t,cycMean,div_le_iff₀ (by positivity),one_mul]
    calc
      _ ≤ ∑ _ : ZMod P, (1:ℝ) := sum_le_sum fun z _ => by nlinarith [abs_le.mp (h z)]
      _ = _ := by simp [ZMod.card]
  let μ : Law (ZMod P) := ⟨univ,coeff f,fun _ _ => by unfold coeff; positivity,total⟩
  refine ⟨⟨P,NeZero.pos _,?_⟩,μ.push ZMod.toAddCircle,?_⟩
  · intro t
    simp [auto]
  intro t
  rw [Law.push_sum]
  exact auto_expand f t
#print axioms auto_adm
end Folk
