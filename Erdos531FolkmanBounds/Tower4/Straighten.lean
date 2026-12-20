module

public import Erdos531FolkmanBounds.Tower4.Scales
public import Erdos531FolkmanBounds.Tower4.Assembly

/-! REPORT7 §3.3, full implication in the interface of Stmt.lean. -/

@[expose] public section

open Finset
namespace Folk

theorem Law.mass_mono {α : Type} (P : Law α) {p q : α → Prop} (le : ∀ x, p x → q x) :
    P.mass p ≤ P.mass q := by
  apply sum_le_sum
  intro x hx
  split
  · next h => rw [ite_eq_left (le x h)]
  split
  · exact P.nn x hx
  exact le_rfl

theorem straighten : Straighten := by
  intro W N r P tests res proj
  let L := shrink N r 1000
  let e := r⁻¹^8100/(N:ℝ)
  have hr := tests.pos
  have sm := tests.small
  obtain ⟨hl,_,fit,cost⟩ := scale_bounds hr sm (show 0 < 1000 by decide)
    (show 1000 < 10^8 by decide) tests.large
  have hn : 0 < N := by omega
  obtain ⟨tiny,arc₁,arc₂⟩ := arc_scales hr sm tests.large
  obtain ⟨a,E,al⟩ := align hl hr sm proj tiny
  refine ⟨a,?_,?_⟩
  · let μ := blockLaw W hn 3 1
    have c : 0 < 3*r⁻¹^1000 := by positivity
    have comp := transfer res hn hl (by omega) rfl c.le (fun _ h => D_comp hl fit cost h)
      (show 0 < 3 by decide) 1 (fun y => ‖y-a‖ ≤ 218*e)
    refine ⟨μ,block_spectrum W hn (show 0 < 3 by decide) 1,?_⟩
    apply le_trans _ (μ.mass_mono (p := fun y => ‖y-a‖ ≤ 218*e) (fun _ h => h.trans arc₁))
    apply le_of_mul_le_mul_left _ (pow_pos c 3)
    exact (slope_cost hr sm).trans ((offset hl hr sm al).trans comp)
  · have out := res.outside hn rfl hl al.few
    have t := near_high hr sm al (proj.err 3 (by simp)) out
      (fun z => r⁻¹^30000/N ≤ ‖z.2‖) res.high
    apply le_trans _ (res.dom hn (fun z => ‖z.2 - z.1 • a‖ ≤ r⁻¹^10000/N ∧
      r⁻¹^30000/N ≤ ‖z.2‖))
    exact t.trans (P.mass_mono fun _ h => ⟨h.1.trans arc₂,h.2⟩)

theorem section3_of_graph (restrict : RestrictGraph) (project : ProjectGraph) : Section3 :=
  findSlope restrict project straighten
#print axioms straighten
#print axioms section3_of_graph
end Folk
