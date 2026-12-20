module

public import Erdos531FolkmanBounds.Tower3.AlignTests

/-! The broad balls of (8) can be used in both smaller calls.
Take the same allowance for the radius and reciprocal mass. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H R W k m B : ℕ} {ι : Type} {μ : Law Tor} {θ : Tor}

def broad (μ : Law Tor) (H R : ℕ) (θ : Tor) :=
  tol R ≤ μ.mass (fun z => ‖z-θ‖ ≤ R/(H:ℝ))

def centre (H : ℕ) (θ : Tor) (j : ℤ) : Tor := θ + ((j:ℝ)/H : ℝ)

theorem cover_centre (hh : 0 < H) (hr : 0 < R) (θ z : Tor) (hz : ‖z-θ‖ ≤ R/(H:ℝ)) :
    ∃ j ∈ box (2*R), ‖z-centre H θ j‖ ≤ 1/(H:ℝ) := by
  obtain ⟨t,ht,nt⟩ := shortLift (z-θ)
  let j := round (t*H)
  have hj : |t*H - (j:ℝ)| ≤ 1/2 := abs_sub_round _
  have h : (0:ℝ) < H := by exact_mod_cast hh
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hh
  have r : (1:ℝ) ≤ R := by exact_mod_cast hr
  have lim : |t*H| ≤ R := by rw [abs_mul,abs_of_pos h,nt]; exact (le_div_iff₀ h).mp hz
  have mj : |(j:ℝ)| ≤ 2*R := by
    obtain ⟨u,v⟩ := abs_le.mp hj
    obtain ⟨a,b⟩ := abs_le.mp lim
    rw [abs_le]
    constructor <;> linarith
  refine ⟨j,?_,?_⟩
  · rw [box,mem_Icc]; exact_mod_cast abs_le.mp mj
  have u : |t - (j:ℝ)/H| ≤ (1/2)/H := by
    rw [sub_div' h.ne',abs_div,abs_of_pos h,div_le_div_iff_of_pos_right h]
    exact hj
  have v : (1/2:ℝ)/H ≤ 1/2 := (div_le_self (by norm_num) h1)
  rw [centre,← sub_sub,← ht,← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; exact u.trans v)]
  exact u.trans (div_le_div_of_nonneg_right (by norm_num) h.le)

theorem near_centre (hh : 0 < H) (hr : 0 < R) (hw : 5*R^2 < W)
    (mass : broad μ H R θ) :
    ∃ z, heavy μ H (tol W) z ∧ ‖θ-z‖ ≤ 2*R/(H:ℝ) := by
  let p (j : ℤ) (z : Tor) := ‖z-centre H θ j‖ ≤ 1/(H:ℝ)
  have total := mass.trans (μ.union_bound _ (box (2*R)) p (cover_centre hh hr θ))
  obtain ⟨j,hj,mj⟩ : ∃ j ∈ box (2*R), tol W ≤ μ.mass (p j) := by
    by_contra! h
    have w : 0 < W := by omega
    have u := total.trans (sum_le_sum (fun j hj => (h j hj).le))
    rw [sum_const,nsmul_eq_mul,box_card,tol,tol,mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul] at u
    have b : W ≤ (2*(2*R)+1)*R := by exact_mod_cast u
    nlinarith
  refine ⟨centre H θ j,mj,?_⟩
  have b : |(j:ℝ)| ≤ 2*R := by
    rw [box,mem_Icc] at hj
    exact_mod_cast abs_le.mpr hj
  rw [centre,← sub_sub,sub_self,zero_sub,norm_neg]
  have nrm (t : ℝ) : ‖(t : Tor)‖ ≤ |t| := by
    rw [AddCircle.norm_eq,inv_one,one_mul,mul_one]
    simpa only [Int.cast_zero,sub_zero]
      using round_le t 0
  apply (nrm _).trans
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) H)]
  exact div_le_div_of_nonneg_right b (by positivity)

namespace Grid
variable (g : Grid k m H B) {a : ℕ}

theorem scaled_small (ha : a ≤ k) (large : 2*R ≤ g.T) {z : Tor}
    (hz : ‖z‖ ≤ 2*R/(H:ℝ)) : ‖(g.q^a) • z‖ ≤ 1/(g.T:ℝ)^2 := by
  have hl := g.len
  have hh := g.len.trans_le g.size
  apply norm_nsmul_le.trans
  apply (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : g.q^a*(2*R)*g.T^2 ≤ H := by
    apply le_trans _ g.upper
    rw [mul_assoc,mul_pow (g.q^k),← pow_mul]
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right g.step (ha.trans (Nat.le_mul_of_pos_right _ (by decide)))
    · exact (Nat.mul_le_mul_right _ large).trans (by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hl (by decide))
  exact_mod_cast h

theorem tight {F : ι → Test k m} {y : Tup m} (good : Good F (tol W) g y)
    (hr : 0 < R) (hw : 5*R^2 < W) (large : 2*R ≤ g.T) (i : ι)
    (mass : broad ((F i).μ y) H R θ) :
    ‖(g.q^(F i).a) • θ‖ ≤ 2/(g.T:ℝ)^2 := by
  obtain ⟨z,hz,near⟩ := near_centre (g.len.trans_le g.size) hr hw mass
  have h := g.scaled_small (a := (F i).a) (by have := (F i).budget; omega) large near
  rw [smul_sub] at h
  apply (norm_le_norm_sub_add _ ((g.q^(F i).a) • z)).trans
  exact (add_le_add h (good i z hz)).trans_eq (by rw [← add_div,one_add_one_eq_two])

theorem pushed (ha : a ≤ k) (large : 2*R ≤ g.T) (hw : R ≤ W) (hr : 0 < R)
    (mass : broad μ H R θ) :
    heavy (μ.push (fun z => (g.q^a) • z)) g.T (tol W) ((g.q^a) • θ) := by
  unfold heavy
  rw [Law.push_mass]
  apply le_trans (b := tol R) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw))
  apply mass.trans
  apply Law.mass_mono
  intro z hz
  rw [← smul_sub]
  apply (g.scaled_small ha large (z := z-θ) (hz.trans (by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) R]))).trans
  exact one_div_le_one_div_of_le (by exact_mod_cast g.len)
    (le_self_pow₀ (by exact_mod_cast g.len) (by decide))

#print axioms cover_centre
#print axioms near_centre
#print axioms scaled_small
#print axioms tight
#print axioms pushed
end Grid
end Folk.Align
