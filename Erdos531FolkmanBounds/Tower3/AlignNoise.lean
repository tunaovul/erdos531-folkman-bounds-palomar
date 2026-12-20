module

public import Erdos531FolkmanBounds.Tower3.AlignAtoms

/-! A bounded perturbation of each true frequency. Instead of removing
tails from the 48-fold convolution, pay for them in the path integral. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H R : ℕ}

def noise (R : ℕ) : Law ℤ where
  supp := box R
  wt j := envelope j / 18
  nn j _ := div_nonneg (envelope_nn _) (by norm_num)
  total := by
    rw [← sum_div,envelope_sum]
    exact (div_le_one (by norm_num : (0:ℝ) < 18)).mpr (sub_le_self _ (by positivity))

def perturb (H : ℕ) (v : Vertex) (j : ℤ) : Vertex :=
  (v.1,rounded H v.2 - gridPt H j)

def blurred (M : Law Vertex) (H R : ℕ) : Law Vertex :=
  (M.bindPairs fun _ => noise R).push fun p => perturb H p.1 p.2

theorem blurred_ev (M : Law Vertex) (H R : ℕ) (f : Vertex → ℝ) :
    (blurred M H R).ev f = M.ev fun v => (noise R).ev fun j => f (perturb H v j) := by
  rw [blurred,Law.push_ev]
  simp only [Law.ev,Law.bindPairs,sum_sigma,mul_sum,mul_assoc]

theorem perturb_dist (hh : 0 < H) (v : Vertex) (j : ℤ) (hj : j ∈ (noise R).supp) :
    H * ‖v.2 - (perturb H v j).2‖ ≤ R+1 := by
  have a : |(j:ℝ)| ≤ R := by
    change j ∈ box R at hj
    rw [box,mem_Icc] at hj
    exact_mod_cast abs_le.mpr hj
  have b : H*‖gridPt H j‖ ≤ R := by
    have nrm (x : ℝ) : ‖(x : Tor)‖ ≤ |x| := by
      rw [AddCircle.norm_eq,inv_one,one_mul,mul_one]
      simpa only [Int.cast_zero,sub_zero] using round_le x 0
    apply (mul_le_mul_of_nonneg_left (nrm _) (Nat.cast_nonneg H)).trans
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) H),mul_div_cancel₀ _ (by positivity)]
    exact a
  simp only [perturb,sub_sub_eq_add_sub]
  rw [add_sub_right_comm]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg H)).trans
  linarith only [b,rounded_dist hh v.2]

def chance (H R : ℕ) (a b : Tor) :=
  (noise R).mass (fun j => rounded H a - gridPt H j = b)

theorem at_le_mass {α : Type} (M : Law α) {v : α} (hv : v ∈ M.supp)
    {p : α → Prop} (hp : p v) : M.wt v ≤ M.mass p := by
  rw [Law.mass_eq]
  exact single_le_sum (fun i hi => M.nn i (mem_filter.mp hi).1) (mem_filter.mpr ⟨hv,hp⟩)

theorem kernel_noise (hh : 0 < H) (hr : 12 ≤ R) (a b c : Tor) :
    K H (a-(b-c)) ≤ 18*chance H R a (rounded H b-rounded H c) + tol R := by
  let u := a-(b-c)
  let v := rounded H a - (rounded H b - rounded H c)
  have per : (H:ℤ) • v = 0 := by simp [v,rounded,smul_sub,grid_period hh]
  obtain ⟨j,_,eq,d⟩ := grid_index hh v per
  have k' : ‖v‖ ≤ ‖u‖ + (‖a-rounded H a‖ + (‖b-rounded H b‖ + ‖c-rounded H c‖)) := by
    have q := norm_sub_le u ((a-rounded H a) - ((b-rounded H b)-(c-rounded H c)))
    rw [show u - ((a-rounded H a) - ((b-rounded H b)-(c-rounded H c))) = v by
      unfold u v; abel] at q
    exact q.trans (add_le_add le_rfl ((norm_sub_le _ _).trans
      (add_le_add le_rfl (norm_sub_le _ _))))
  have e : K H u ≤ envelope j := by
    apply envelope_bound hh
    rw [d]
    linarith only [mul_le_mul_of_nonneg_left k' (Nat.cast_nonneg H),
      rounded_dist hh a,rounded_dist hh b,rounded_dist hh c]
  apply e.trans
  by_cases hj : j ∈ box R
  · have t : envelope j / 18 ≤ chance H R a (rounded H b - rounded H c) := by
      have h : j ∈ (noise R).supp := hj
      unfold chance
      refine at_le_mass _ h ?_
      rw [eq]
      unfold v
      abel
    have z : 0 ≤ tol R := by unfold tol; positivity
    linarith only [z,t]
  have rr : (12:ℝ) ≤ R := by exact_mod_cast hr
  have pos : (0:ℝ) < R := by linarith
  have lb : (R:ℝ) < |(j:ℝ)| := by
    apply lt_of_not_ge
    intro h
    apply hj
    rw [box,mem_Icc]
    exact_mod_cast abs_le.mp h
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by norm_num) ((noise R).mass_nn _)))
  unfold envelope tol
  rw [div_le_div_iff₀ (by positivity) pos]
  nlinarith

#print axioms blurred_ev
#print axioms perturb_dist
#print axioms at_le_mass
#print axioms kernel_noise
end Folk.Align
