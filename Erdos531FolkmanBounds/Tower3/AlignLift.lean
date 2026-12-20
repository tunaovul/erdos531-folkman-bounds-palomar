module

public import Erdos531FolkmanBounds.Tower3.AlignFourier

/-! Bogolyubov's argument applied to the unnormalized horizontal marginal. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H : ℕ} {P : Law Vertex} {r : ℝ}

theorem transform_zero (P : Law Vertex) : ‖transform P 0‖ = total P := by
  have h : transform P 0 = (↑(total P) : ℂ) := by
    simp [transform,total,Law.mass,Complex.real_smul,Complex.ofReal_sum]
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (total_nn _)]

theorem diagonal (hh : 0 < H) (bound : ∀ x, row P x ≤ 1/H) :
    (differences P).mass (fun v => v.1 = 0) ≤ 1/H := by
  rw [← Law.ev_ind,differences_ev]
  apply Law.sum_le _ (by positivity)
  intro v _
  apply le_trans _ (bound v.1)
  rw [row,← Law.ev_ind]
  apply Law.ev_mono
  intro w _
  by_cases h : w.1 = v.1
  · simp [h]
  simp [sub_eq_zero,h,Ne.symm h]

theorem parseval (hh : 0 < H) [NeZero (16*H)]
    (bound : ∀ x, row P x ≤ 1/H) (supp : ∀ v ∈ P.supp, v.1 ∈ box H) :
    ∑ a : ZMod (16*H), ‖transform P (ZMod.toAddCircle a)‖^2 ≤ 16 := by
  have h := power (N := 16*H) P 0 (by
    intro v hv w hw
    have a := supp v hv
    have b := supp w hw
    rw [box,mem_Icc] at a b
    rw [abs_lt]
    omega)
  simp only [zero_smul,phase_zero,Complex.one_re,one_mul] at h
  rw [h]
  apply (mul_le_mul_of_nonneg_left (diagonal hh bound) (Nat.cast_nonneg _)).trans
  push_cast
  exact le_of_eq (by field_simp)

theorem good_phase {θ : Tor} (h : ‖θ‖ ≤ 1/100) : 0 ≤ (phase θ).re := by
  have b := (Complex.re_le_norm (1-phase θ)).trans
    ((norm_sub_rev _ _).le.trans (phase_bounds θ).2)
  rw [Complex.sub_re,Complex.one_re] at b
  linarith

theorem four_sum {N : ℕ} [NeZero N] (hr : 0 < r) (h : ℕ)
    (mass : r^3 ≤ total P)
    (lift : ∀ θ, r^10 ≤ ‖transform P θ‖ → ‖h • θ‖ ≤ 1/100) :
    r^12 ≤ (∑ a : ZMod N, (phase ((h:ℤ) • ZMod.toAddCircle a)).re *
      ‖transform (differences P) (ZMod.toAddCircle a)‖^2) +
      r^20 * ∑ a : ZMod N, ‖transform P (ZMod.toAddCircle a)‖^2 := by
  let t (a : ZMod N) := ‖transform P (ZMod.toAddCircle a)‖
  let c (a : ZMod N) := (phase (h • ZMod.toAddCircle a)).re
  have nn (a : ZMod N) (_ : a ∈ univ) : 0 ≤ c a * (t a ^ 2)^2 + r^20*t a^2 := by
    rcases le_total (r^10) (t a) with hi|lo
    · have u : 0 ≤ c a := good_phase (lift _ hi)
      positivity
    have u : -1 ≤ c a := (abs_le.mp ((Complex.abs_re_le_norm _).trans (phase_norm _).le)).1
    have v : t a ^ 2 ≤ r^20 := (pow_le_pow_left₀ (norm_nonneg _) lo 2).trans_eq
      (by rw [← pow_mul])
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (t a ^ 2)),
      mul_le_mul_of_nonneg_right v (sq_nonneg (t a))]
  simp only [differences_ft,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    natCast_zsmul,mul_sum,← sum_add_distrib]
  apply le_trans _ (single_le_sum nn (mem_univ 0))
  simp only [c,t,map_zero,smul_zero,phase_zero,Complex.one_re,one_mul,transform_zero]
  apply le_add_of_le_of_nonneg _ (by positivity)
  simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) mass 4

theorem lift_from_transform (hh : 0 < H) (hr : 0 < r) (sm : r ≤ 1/2^30)
    (mass : r^2/2 ≤ total P)
    (bound : ∀ x, row P x ≤ 1/H) (supp : ∀ v ∈ P.supp, v.1 ∈ box H)
    (h : ℕ) (small : h ≤ H)
    (lift : ∀ θ, r^10 ≤ ‖transform P θ‖ → ‖h • θ‖ ≤ 1/100) :
    ∃ z, ((h:ℤ),z) ∈ twice P.supp := by
  let _ : NeZero (16*H) := ⟨by positivity⟩
  have large : r^3 ≤ total P := by
    linarith only [mass,pow_gap hr sm (by decide : 2 < 3),pow_pos hr 3]
  have t := four_sum (N := 16*H) hr h large lift
  have lim (v) (hv : v ∈ (differences P).supp) :
      -(2*(H:ℤ)) ≤ v.1 ∧ v.1 ≤ 2*(H:ℤ) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := differences_mem hv
    have u := supp a ha
    have w := supp b hb
    rw [box,mem_Icc] at u w
    rw [Prod.fst_sub]
    omega
  have eq := power (N := 16*H) (differences P) h (by
    intro v hv w hw
    have u := lim v hv
    have b := lim w hw
    rw [abs_lt]
    omega)
  rw [eq] at t
  have b := mul_le_mul_of_nonneg_left (parseval hh bound supp) (pow_nonneg hr.le 20)
  by_contra! no
  have z : (differences (differences P)).mass (fun v => v.1 = h) = 0 := by
    apply sum_eq_zero
    intro v hv
    split
    · next e =>
      obtain ⟨a,ha,b,hb,rfl⟩ := differences_mem hv
      obtain ⟨u,hu,w,hw,rfl⟩ := differences_mem ha
      obtain ⟨y,hy,x,hx,rfl⟩ := differences_mem hb
      exfalso
      apply no ((u-w-(y-x)).2)
      rw [← e,Prod.mk.eta]
      exact ⟨u,hu,w,hw,x,hx,y,hy,by abel⟩
    rfl
  rw [z,mul_zero] at t
  linarith only [t,b,pow_gap hr sm (by decide : 12 < 20),pow_pos hr 12]

#print axioms transform_zero
#print axioms diagonal
#print axioms parseval
#print axioms good_phase
#print axioms four_sum
#print axioms lift_from_transform
end Folk.Align
