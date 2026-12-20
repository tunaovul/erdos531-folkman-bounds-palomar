module

public import Erdos531FolkmanBounds.Tower3.AlignMajorant

/-! L¹ change of the transform under trimming, and the row and box bounds. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {P M : Law Vertex} {H : ℕ} {r : ℝ}

theorem mass_dom {α : Type} {A B : Law α} (sub : A.supp ⊆ B.supp)
    (dom : ∀ x ∈ A.supp, A.wt x ≤ B.wt x) (p : α → Prop) : A.mass p ≤ B.mass p := by
  rw [Law.mass_eq,Law.mass_eq]
  apply le_trans (b := ∑ x ∈ A.supp with p x, B.wt x)
  · exact sum_le_sum fun x hx => dom _ (mem_filter.mp hx).1
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
    (fun x hx _ => B.nn _ (mem_filter.mp hx).1)

theorem transform_trim (sub : P.supp ⊆ M.supp)
    (dom : ∀ p, P.mass p ≤ M.mass p) (θ : Tor) :
    ‖transform P θ‖ ≤ ‖transform M θ‖ + (total M - total P) := by
  let w (v : Vertex) := if v ∈ P.supp then P.wt v else 0
  have le (v) (hv : v ∈ M.supp) : w v ≤ M.wt v := by
    by_cases h : v ∈ P.supp
    · have t := dom (fun u => u = v)
      have single (L : Law Vertex) (m : v ∈ L.supp) :
          L.mass (fun u => u = v) = L.wt v := by
        rw [Law.mass,sum_eq_single_of_mem v m]
        · simp
        intro z _ hz
        simp [hz]
      rw [single P h,single M hv] at t
      simpa [w,h] using t
    simpa [w,h] using M.nn v hv
  have ext : M.supp.filter (fun v => v ∈ P.supp) = P.supp := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
  have wt : (∑ v ∈ M.supp, w v) = total P := by
    unfold w
    rw [← sum_filter,ext]
    simp [total,Law.mass]
  have f : transform P θ = ∑ v ∈ M.supp, w v • phase (v.1 • (-θ)) := by
    simp only [w,ite_smul,zero_smul,← sum_filter,ext,transform]
  apply (norm_le_norm_sub_add _ (transform M θ)).trans
  rw [add_comm]
  apply add_le_add_right
  rw [norm_sub_rev,f,transform,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← wt,show total M = ∑ v ∈ M.supp, M.wt v by simp [total,Law.mass],← sum_sub_distrib]
  apply sum_le_sum
  intro v hv
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (le v hv)),
    phase_norm,mul_one]

namespace Slice
variable (S : Slice)

theorem row_bound (hh : 0 < H) (x : ℤ) : row (S.law hh) x ≤ 1/H := by
  rw [row,← Law.ev_ind,S.integral hh]
  apply le_trans (b := av H fun j => if j = x then 1 else 0)
  · apply av_mono
    intro j _
    by_cases h : j = x
    · simpa [h] using (S.μ j).ev_const zero_le_one
    simp [h,Law.ev]
  by_cases h : x ∈ box H
  · simpa [av,smul_eq_mul,mul_ite,h] using D_le hh x
  simp [av,smul_eq_mul,mul_ite,h]

theorem in_box (hh : 0 < H) (v : Vertex) (hv : v ∈ (S.law hh).supp) :
    v.1 ∈ box H := by
  obtain ⟨⟨i,z⟩,mem,rfl⟩ := mem_image.mp hv
  exact (mem_sigma.mp mem).1

variable {S} {hh : 0 < H}

theorem Retained.bound (ret : S.Retained hh r P) (x : ℤ) : row P x ≤ 1/H :=
  (mass_dom ret.sub ret.dom _).trans (S.row_bound hh x)

theorem Retained.boxed (ret : S.Retained hh r P) (v : Vertex) (hv : v ∈ P.supp) :
    v.1 ∈ box H := S.in_box hh v (ret.sub hv)

theorem Retained.major (ret : S.Retained hh r P) (θ : Tor) :
    ‖transform P θ‖ ≤ smooth (S.horLaw hh) H θ + r^160 := by
  obtain ⟨v,dom,loss⟩ := ret.anchor
  have sub : P.supp ⊆ (star S.base hh (S.law hh) v).supp := ret.sub
  exact (transform_trim sub dom θ).trans
    (add_le_add (S.star_bound hh v θ) (by linarith only [loss]))

#print axioms mass_dom
#print axioms transform_trim
#print axioms row_bound
#print axioms in_box
#print axioms Retained.bound
#print axioms Retained.boxed
#print axioms Retained.major
end Slice
end Folk.Align
