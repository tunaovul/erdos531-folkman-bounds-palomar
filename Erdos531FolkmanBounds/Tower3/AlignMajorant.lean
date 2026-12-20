module

public import Erdos531FolkmanBounds.Tower3.AlignLift

/-! The full horizontal marginal is a wave whose weights come from the
parent before horizontal dilation. The translated phase stays in the amplitude. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

open scoped ComplexConjugate
variable {H : ℕ}

theorem complex_kernel (W : Plane) (H : ℕ) (v : Vertex) :
    (W.B H v : ℂ) = av H fun t => W.W v.1 t * phase (-(t • v.2)) := by
  rw [W.B_eq,← (W.rows v.1).modMean_eq]
  simp only [modMean,smul_neg]

namespace Slice
variable (S : Slice)

def amp (v : Vertex) (p : Column) :=
  colAmp (S.toParent v) p * phase (S.l • colFreq p)

theorem amp_norm (v : Vertex) (p : Column) : ‖S.amp v p‖ ≤ 1 := by
  simp [amp,colAmp]

def densityAt (H : ℕ) (v : Vertex) (x : ℤ) : ℂ :=
  ∑ a ∈ (S.μ x).supp, (S.μ x).wt a • (S.base.B H ((x,a)-v) : ℂ)

theorem density_parent (hh : 0 < H) (v : Vertex) (x : ℤ) :
    S.densityAt H v x = wave (columnLaw S.parent hh) colFreq (colAmp (S.toParent v))
      (S.l + (S.c:ℤ)*x) := by
  rw [column_wave]
  unfold densityAt
  simp only [← S.parent_diff,complex_kernel,av,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [S.spec x t,map_sum,mul_sum,sum_mul,smul_sum]
  apply sum_congr rfl
  intro a _
  have e : phase (-(t • (a-v.2))) = conj (phase (t • a)) * phase (t • v.2) := by
    rw [← phase_neg,← phase_add,smul_sub]
    congr 1
    abel
  simp only [Prod.fst_sub,Prod.snd_sub,toParent,e,Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

theorem density_wave (hh : 0 < H) (v : Vertex) :
    S.densityAt H v = wave (columnLaw S.parent hh)
      (fun p => S.c • colFreq p) (S.amp v) := by
  funext x
  rw [S.density_parent hh]
  unfold wave
  apply sum_congr rfl
  intro p _
  rw [add_smul,phase_add,mul_comm (S.c:ℤ),mul_smul,natCast_zsmul,amp,mul_assoc]

theorem star_transform (hh : 0 < H) (v : Vertex) (θ : Tor) :
    transform (star S.base hh (S.law hh) v) θ =
      modMean H (S.densityAt H v) θ := by
  have t :
      transform (star S.base hh (S.law hh) v) θ =
      ∑ z ∈ (S.law hh).supp, (S.law hh).wt z •
        ((S.base.B H (z-v) : ℂ) * phase (z.1 • (-θ))) := by
    unfold transform star
    simp only [Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  rw [t,law,push_complex _ _
    (fun z : Vertex => (S.base.B H (z-v) : ℂ) * phase (z.1 • (-θ)))]
  simp only [Law.bindPairs,triangleLaw,sum_sigma,modMean,av,densityAt,
    sum_mul,smul_sum,Complex.real_smul,Complex.ofReal_mul,mul_assoc,mul_sum]

theorem star_bound (hh : 0 < H) (v : Vertex) (θ : Tor) :
    ‖transform (star S.base hh (S.law hh) v) θ‖ ≤ smooth (S.horLaw hh) H θ := by
  rw [star_transform,S.density_wave hh,horLaw,Law.push_comp]
  exact wave_dom _ _ _ (fun p _ => S.amp_norm v p) _ _

#print axioms complex_kernel
#print axioms amp_norm
#print axioms density_parent
#print axioms density_wave
#print axioms star_transform
#print axioms star_bound
end Slice
end Folk.Align
