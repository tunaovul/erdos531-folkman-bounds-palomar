module

public import Erdos531FolkmanBounds.Tower4.TestClosure

/-! REPORT7 §2 lines 49–54. The exact 2pM/N loss via the first absolute
moment of D and the inverse-square bound on the kernel. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

theorem D_first {M : ℕ} (hm : 0 < M) :
    av M (fun i => |(i:ℝ)|) ≤ M/2 := by
  have h : (0:ℤ) ∈ box M := by simp [box]
  have m : (0:ℝ) < M := by exact_mod_cast hm
  unfold av
  rw [← add_sum_erase _ _ h]
  simp only [smul_eq_mul,Int.cast_zero,abs_zero,mul_zero,zero_add]
  calc
    _ ≤ ∑ _i ∈ (box M).erase 0, (1:ℝ)/4 := by
      apply sum_le_sum
      intro i hi
      rw [D_inside (mem_of_mem_erase hi),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((M:ℝ) - 2*|(i:ℝ)|)]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem h,box_card,Nat.add_sub_cancel]
      push_cast
      ring

theorem K_linear {M : ℕ} (hm : 0 < M) (a : Tor) : 1 - K M a ≤ 4*M*‖a‖ := by
  have t := av_norm M (fun i => (1:ℂ) - phase (i • a))
  rw [av_sub,av_const hm,transform,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at t
  apply (le_abs_self _).trans (t.trans _)
  calc
    _ ≤ av M (fun i => 7*‖a‖ * |(i:ℝ)|) := by
      apply av_mono
      intro i _
      rw [norm_sub_rev]
      apply (phase_bounds _).2.trans
      rw [mul_right_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_zsmul_le _ _) (by norm_num)
    _ ≤ _ := by
      rw [av_left]
      nlinarith [mul_le_mul_of_nonneg_left (D_first hm) (norm_nonneg a),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (norm_nonneg a)]

theorem K_diameter {N M p : ℕ} {s : ℝ} (hn : 0 < N) (hm : 0 < M)
    (fit : (p:ℝ)*M ≤ s*N) (a : Tor) : K N a ≤ K M (p • a) + 2*s := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have sp : 0 ≤ s := nonneg_of_mul_nonneg_left (le_trans (by positivity) fit) n
  have d : 2*N*‖a‖ * K N a ≤ 1 := by
    rcases le_total (2*N*‖a‖) 1 with h|h
    · exact (mul_le_of_le_one_right (by positivity) (K_le N a)).trans h
    exact (mul_le_mul_of_nonneg_right (by nlinarith : 2*N*‖a‖ ≤ (2*N*‖a‖)^2)
      (K_nn N a)).trans (K_decay hn a)
  have u : (1-K M (p • a)) * K N a ≤ 2*s := by
    calc
      _ ≤ 4*M*((p:ℝ)*‖a‖) * K N a :=
        mul_le_mul_of_nonneg_right ((K_linear hm _).trans
          (mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity))) (K_nn N a)
      _ = 4*(p*M)*(‖a‖ * K N a) := by ring
      _ ≤ 4*(s*N)*(‖a‖ * K N a) := by
        have := K_nn N a
        gcongr
      _ = 2*s*(2*N*‖a‖ * K N a) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) d
  linarith [mul_le_of_le_one_right (K_nn M (p • a)) (K_le N a)]

theorem Law.push_ev {α β : Type} [DecidableEq β] (μ : Law α) (f : α → β) (g : β → ℝ) :
    (μ.push f).ev g = μ.ev (fun x => g (f x)) := by
  rw [Law.ev,Law.ev,← sum_fiberwise_of_maps_to (g := f) (t := μ.supp.image f)
    (fun a ha => mem_image_of_mem _ ha)]
  apply sum_congr rfl
  intro a _
  change (∑ z ∈ μ.supp with f z = a, μ.wt z)*g a = _
  rw [sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

theorem Law.ev_loss {α : Type} (μ : Law α) {f g : α → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ a, f a ≤ g a + s) : μ.ev f ≤ μ.ev g + s := by
  have b := μ.ev_mono (fun a _ => h a)
  rw [Law.ev_add] at b
  exact b.trans (add_le_add le_rfl (μ.ev_const hs))

theorem admissible.change {f : ℤ → ℂ} (h : admissible f) {N M p : ℕ} {s : ℝ}
    (hn : 0 < N) (hm : 0 < M) (hs : 0 ≤ s) (fit : (p:ℝ)*M ≤ s*N) :
    (Folk.av N f).re ≤ (Folk.av M (fun i => f (p*i))).re + 2*s := by
  obtain ⟨μ,e⟩ := h.2
  rw [e.average,(e.dilate p).average,Complex.ofReal_re,Complex.ofReal_re,Law.push_ev]
  exact μ.ev_loss (by positivity) (K_diameter hn hm fit)

def UnitReal (z : ℂ) := 0 ≤ z.re ∧ z.re ≤ 1 ∧ (z.re : ℂ) = z

theorem admissible.realMean {f : ℤ → ℂ} (h : admissible f) (N : ℕ) : UnitReal (Folk.av N f) := by
  obtain ⟨μ,e⟩ := h.2
  rw [e.average]
  simp only [UnitReal,Complex.ofReal_re]
  exact ⟨μ.ev_nn fun _ _ => K_nn _ _,μ.sum_le zero_le_one fun _ _ => K_le _ _,trivial⟩

#print axioms K_diameter
#print axioms admissible.change
end Folk
