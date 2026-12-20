module

public import Erdos531FolkmanBounds.Tower3.MomentE

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k m L H : ℕ} [NeZero L] {f : ZMod L → ℝ}

theorem small_tail (hk : 2 ≤ k) (mk : m ≤ k) :
    (m:ℝ)*(1/(penalty k:ℝ)) < 1/(rare k:ℝ) := by
  have pp : 0 < penalty k := by unfold penalty; positivity
  have rp : 0 < rare k := by unfold rare; positivity
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (rare k) mk).trans_lt (penalty_large hk)

theorem random_E (d : Noise) (hk : 2 ≤ k) (mk : m ≤ k) (h : Colour f) (ha : 0 < cycMean f)
    (ν : Law (Tup m)) (high : 1/(rare k:ℝ) ≤ ν.ev (d.risk k f)) :
    ∃ j, 0 < j ∧ j ≤ m ∧ gain k j (cycMean f) ≤ d.central f j (order k) := by
  by_contra! low
  have h' := d.risk_bound hk mk h ha (fun j p l => (low j p l).le)
  exact (small_tail hk mk).not_ge (high.trans (ν.sum_le (by positivity) fun v _ => h' v))

theorem excess (hk : 2 ≤ k) (mk : m ≤ k) (h : Colour f) (ha : 0 < cycMean f)
    (hh : 0 < H) (a : ℤ) (v : Tup m)
    (high : 1/(rare k:ℝ) ≤ vecAv H (fun x => failure k f (v+mulTuple a x))) :
    ∃ j, 0 < j ∧ j ≤ m ∧ gain k j (cycMean f) ≤ raw f j a H (order k) := by
  have u : 1/(rare k:ℝ) ≤ (triangular hh a).risk k f v := by
    rw [Noise.risk,Noise.tri_product]; exact high
  obtain ⟨j,p,l,q⟩ := (triangular hh a).E hk mk h ha ⟨v,u⟩
  rw [Noise.central,Noise.tri_product] at q
  exact ⟨j,p,l,q⟩

#print axioms small_tail
#print axioms random_E
#print axioms excess
end Folk.Moment
