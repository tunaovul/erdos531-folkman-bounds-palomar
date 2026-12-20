module

public import Erdos531FolkmanBounds.Tower4.Waves

/-! Strong form of REPORT7 §3.2 line 142: after rescaling, dominated
waves are nearly constant in mean absolute deviation. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem av_change {L N : ℕ} (le : L ≤ N) {C : ℝ} (hc : 0 ≤ C)
    (comp : ∀ x ∈ box L, D L x ≤ C * D N x) {f : ℤ → ℝ} (nn : ∀ x, 0 ≤ f x) :
    av L f ≤ C * av N f := by
  calc
    _ ≤ C * ∑ x ∈ box L, D N x * f x := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      rw [smul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (comp x hx) (nn x)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      simp only [av,smul_eq_mul]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [box,mem_Icc] at *
        omega
      exact fun i _ _ => mul_nonneg (D_nn N i) (nn i)

theorem outer_smooth {N : ℕ} (hn : 0 < N) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f) (flat : variance N f ≤ r^(10^6:ℕ))
    {a : Tor} (far : r⁻¹^800/N < ‖a‖) : smooth μ N a ≤ r^1590 := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  rw [div_lt_iff₀ n] at far
  have k := K_tail hn (by positivity : 0 < r⁻¹^800)
    (by linarith [mul_nonneg n.le (norm_nonneg a)] : r⁻¹^800 ≤ 2*N*‖a‖)
  rw [← pow_mul,inv_pow,inv_inv] at k
  have t : variance N f ≤ (r^500000)^2 := by rw [← pow_mul]; exact flat
  apply (hf.smooth_le hn (by positivity) t a).trans
  linarith [pow_gap hr sm (show 1590 < 800*2 by decide),
    pow_gap hr sm (show 1590 < 500000 by decide), pow_pos hr 1590]

variable {α : Type}

theorem low_wave (μ : Law α) (ω : α → Tor) (c : α → ℂ)
    (hc : ∀ i ∈ μ.supp, ‖c i‖ ≤ 1) {N L : ℕ} (hn : 0 < N) {r : ℝ} (hr : 0 < r)
    (fit : (L:ℝ) ≤ r^1000 * N) (lo : ∀ i, c i ≠ 0 → ‖ω i‖ ≤ r⁻¹^800/N)
    {x : ℤ} (hx : x ∈ box L) :
    ‖wave μ ω c x - wave μ ω c 0‖ ≤ 7*r^200 := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have k : 7*L*(r⁻¹^800/N) ≤ 7*r^200 := by
    calc
      _ ≤ 7*(r^1000*N)*(r⁻¹^800/N) := by gcongr
      _ = _ := by
        rw [inv_pow,show r^1000 = r^200*r^800 by rw [← pow_add]]
        field_simp
  rw [wave,wave,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simp only [zero_smul,phase_zero,mul_one,← smul_sub]
  apply le_trans _ (μ.sum_le (f := fun i => ‖c i * phase (x • ω i) - c i‖)
    (by positivity : 0 ≤ 7*r^200) ?_)
  · exact sum_le_sum fun i hi => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (μ.nn i hi)]
  intro i hi
  by_cases nz : c i = 0
  · simp [nz,pow_nonneg hr.le]
  have t := phase_scale hx (ω i) 0
  rw [smul_zero,phase_zero,sub_zero] at t
  rw [show c i * phase (x • ω i) - c i = c i * (phase (x • ω i) - 1) by ring,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hc i hi)).trans
  exact t.trans ((mul_le_mul_of_nonneg_left (lo i nz) (by positivity)).trans k)

theorem wave_flat (μ : Law α) (ω : α → Tor) (c : α → ℂ)
    (hc : ∀ i ∈ μ.supp, ‖c i‖ ≤ 1) {N : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (large : r⁻¹^(10^8:ℕ) ≤ N)
    (flat : variance N (wave μ ω (fun _ => 1)) ≤ r^(10^6:ℕ)) :
    ∃ a : ℂ, av (shrink N r 1000) (fun x => ‖wave μ ω c x - a‖) ≤ 8*r^200 := by
  let L := shrink N r 1000
  obtain ⟨hl,upper,fit,cost⟩ := scale_bounds hr sm (show 0 < 1000 by decide)
    (show 1000 < 10^8 by decide) large
  have hn : 0 < N := by omega
  let d (i : α) := if ‖ω i‖ ≤ r⁻¹^800/N then c i else 0
  let g (i : α) := if ‖ω i‖ ≤ r⁻¹^800/N then 0 else c i
  have hg : av N (fun x => ‖wave μ ω g x‖^2) ≤ r^1590 := by
    refine wave_sq_dom μ ω g (fun i hi => ?_) (by positivity) (fun i _ nz => ?_)
    · unfold g
      split
      · simp
      exact hc i hi
    exact outer_smooth hn hr sm (wave_one μ ω) flat
      (lt_of_not_ge (fun h => nz (ite_eq_left h)))
  have hg' : av L (fun x => ‖wave μ ω g x‖) ≤ r^200 := by
    have cp : 0 ≤ 3*r⁻¹^1000 := by positivity
    have h := av_change (by omega) cp (fun _ h => D_comp hl fit cost h)
      (fun x => sq_nonneg ‖wave μ ω g x‖)
    apply le_of_sq_le_sq _ (by positivity)
    apply ((mean_square hl _).trans h).trans
    apply (mul_le_mul_of_nonneg_left hg cp).trans
    rw [inv_pow, mul_assoc,show r^1590 = r^1000*r^590 by rw [← pow_add],
      inv_mul_cancel_left₀ (by positivity),← pow_mul]
    linarith [pow_gap hr sm (show 200*2 < 590 by decide),pow_pos hr 590]
  have hd : ∀ i ∈ μ.supp, ‖d i‖ ≤ 1 := by
    intro i hi
    unfold d
    split
    · exact hc i hi
    simp
  refine ⟨wave μ ω d 0, ?_⟩
  calc
    _ ≤ av L (fun x => 7*r^200 + ‖wave μ ω g x‖) := by
      apply av_mono
      intro x hx
      have s : wave μ ω c x = wave μ ω d x + wave μ ω g x := by
        rw [wave,wave,wave,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold d g
        split <;> simp
      rw [s,add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add
        (low_wave μ ω d hd hn hr upper (fun i nz => le_of_not_gt
          (fun h => nz (ite_eq_right h.not_ge))) hx) le_rfl)
    _ ≤ _ := by rw [av_add,av_const hl]; linarith
#print axioms wave_flat
end Folk
