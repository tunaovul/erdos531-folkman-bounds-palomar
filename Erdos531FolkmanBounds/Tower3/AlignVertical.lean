module

public import Erdos531FolkmanBounds.Tower3.AlignSigned

/-! The vertical assertion (8) on all original graph sums.
The adapted signed test with D_(4H) satisfies the same allowances. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H X₀ k m : ℕ}

theorem spread_cost (big : 2^30 ≤ X₀) :
    tol (spread X₀) ≤ rate X₀^15444 ∧
    6+48*((cutoff X₀:ℝ)+1) ≤ spread X₀ := by
  have h : 2 ≤ X₀ := by omega
  have p : 0 < X₀ := by omega
  have e (n : ℕ) : (2*X₀)^n ≤ X₀^(2*n) := by
    rw [pow_mul,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _
  constructor
  · unfold tol rate
    rw [div_pow,one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (e 15444).trans (Nat.pow_le_pow_right p (by decide : 2*15444 ≤ 40000))
  have b : 102*cutoff X₀ ≤ spread X₀ := by
    apply (Nat.mul_le_mul (by omega : 102 ≤ X₀) (e 1000)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right p (by decide)
  have c : (1:ℝ) ≤ cutoff X₀ := by exact_mod_cast Nat.one_le_pow _ _ (by positivity : 0 < 2*X₀)
  have t : 102*(cutoff X₀ : ℝ) ≤ spread X₀ := by exact_mod_cast b
  linarith

theorem cluster_to_block (W : Plane) (hh : 0 < H) (R : ℕ)
    {v d : Vertex} (hd : Near H 6 v d)
    (fit : 6+48*((R:ℝ)+1) ≤ spread X₀) :
    H * atom (cluster (edgeLaw W hh R)) d ≤
      (blockLaw W (Nat.mul_pos (by decide : 0 < 4) hh) 47 v.1).mass
        (fun θ => ‖θ - v.2‖ ≤ spread X₀/(H:ℝ)) := by
  let hn : 0 < 4*H := Nat.mul_pos (by decide) hh
  let M := graph W hn
  let p (θ : Tor) := ‖θ-v.2‖ ≤ spread X₀/(H:ℝ)
  have b := cluster_transfer hh R M hd
  have c : atom (cluster (edgeLaw W hh R)) d ≤
      (differences (iid M 24)).mass (fun u => u.1 = v.1 ∧ p u.2) := by
    apply b.trans
    apply Law.mass_mono
    intro u hu
    refine ⟨hu.1.symm,?_⟩
    unfold p
    rw [norm_sub_rev,le_div_iff₀ (by positivity),mul_comm]
    exact hu.2.trans fit
  rw [signed_config] at c
  apply le_trans _ (graph_block W hn (by decide : 0 < 47) v.1 p)
  exact mul_le_mul (by exact_mod_cast (by omega : H ≤ 4*H)) c
    (atom_nn _ _) (Nat.cast_nonneg _)

theorem vertical_detection : VerticalDetection := by
  intro S H X₀ hh big P ret v hv w hw u hu
  obtain ⟨a,ha,b,hb,near⟩ := snap_six hh hv hw hu
  have h := cluster_lower big ret ha hb
  obtain ⟨cost,fit⟩ := spread_cost big
  exact cost.trans (h.trans (cluster_to_block S.base hh (cutoff X₀) near fit))

theorem detection : Detection := detection_of_vertical vertical_detection

theorem rows : Rows k m := rows_of_detection detection

theorem successor (ih : Alignment k m) : Alignment k (m+1) :=
  induction_step ih (graph_of_rows rows)

theorem from_zero (base : Alignment k 0) : Alignment k m :=
  alignment_of_detection base detection

#print axioms spread_cost
#print axioms cluster_to_block
#print axioms vertical_detection
#print axioms detection
#print axioms rows
#print axioms successor
#print axioms from_zero
end Folk.Align
