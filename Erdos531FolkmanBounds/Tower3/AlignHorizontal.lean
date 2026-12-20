module

public import Erdos531FolkmanBounds.Tower3.AlignTrim

/-! Completion of the horizontal graph condition of 531D. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H R X₀ : ℕ}

theorem kernel_mass (hh : 0 < H) (hr : 0 < R) (μ : Law Tor) (θ : Tor) :
    smooth μ H θ ≤ μ.mass (fun z => ‖z-θ‖ ≤ R/(H:ℝ)) + tol R := by
  let p (z : Tor) := ‖z-θ‖ ≤ R/(H:ℝ)
  have b (z) (_ : z ∈ μ.supp) : K H (z-θ) ≤ (if p z then 1 else 0) + tol R := by
    by_cases h : p z
    · rw [ite_eq_left h]
      exact (K_le _ _).trans (le_add_of_nonneg_right (by unfold tol; positivity))
    rw [ite_eq_right h,zero_add]
    have f : (R:ℝ) ≤ 2*H*‖z-θ‖ := by
      have t := (div_lt_iff₀ (by positivity : (0:ℝ) < H)).mp (lt_of_not_ge h)
      linarith only [t,Nat.cast_nonneg (α := ℝ) R]
    apply (K_tail hh (by positivity) f).trans
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_self_pow₀ (by exact_mod_cast hr) (by decide))
  have t := μ.ev_mono b
  rw [Law.ev_add] at t
  apply t.trans
  apply add_le_add _ (μ.ev_const (by unfold tol; positivity))
  rw [← Law.ev_ind]

theorem rate_pos (big : 2^30 ≤ X₀) : 0 < rate X₀ := by
  have h : 0 < X₀ := by omega
  unfold rate
  positivity

theorem rate_small (big : 2^30 ≤ X₀) : rate X₀ ≤ 1/2^30 := by
  have h : (2:ℝ)^30 ≤ X₀ := by exact_mod_cast big
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem spread_bound (big : 2^30 ≤ X₀) : tol (spread X₀) ≤ rate X₀^20 := by
  have h : 2 ≤ X₀ := by omega
  have b : (2*X₀)^20 ≤ spread X₀ := by
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 20).trans
    rw [← sq,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hx : 0 < X₀ := by omega
  unfold rate tol
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast b)

namespace Slice

theorem horizontal_lift {S : Slice} {hh : 0 < H} (big : 2^30 ≤ X₀)
    {P : Law Vertex} (ret : S.Retained hh (rate X₀) P) :
    S.Horizontal hh X₀ P := by
  intro h fit lift
  have hr := rate_pos big
  have sm := rate_small big
  apply lift_from_transform hh hr sm ret.large ret.bound ret.boxed h fit
  intro θ hθ
  apply lift
  have hx : 0 < X₀ := by omega
  have ht := kernel_mass hh (R := spread X₀) (pow_pos hx _) (S.horLaw hh) θ
  unfold broad
  linarith only [ht,hθ,ret.major θ,spread_bound big,pow_gap hr sm (by decide : 10 < 20),
    pow_gap hr sm (by decide : 10 < 160),pow_pos hr 20]

end Slice

def VerticalDetection : Prop :=
  ∀ (S : Slice) {H X₀ : ℕ} (hh : 0 < H), 2^30 ≤ X₀ →
    ∀ P, S.Retained hh (rate X₀) P → S.Vertical hh X₀ P

theorem detection_of_vertical (v : VerticalDetection) : Detection :=
  fun S _ _ hh big P ret => ⟨Slice.horizontal_lift big ret,v S hh big P ret⟩

open Slice
#print axioms kernel_mass
#print axioms rate_pos
#print axioms rate_small
#print axioms spread_bound
#print axioms horizontal_lift
#print axioms detection_of_vertical
end Folk.Align
