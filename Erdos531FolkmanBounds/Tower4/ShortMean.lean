module

public import Erdos531FolkmanBounds.Tower4.Energy

/-! REPORT7 §3.1 line 102. Compare both low mass and the old mean to the
short-kernel mean. Direct kernel estimates suffice at these scales. -/

@[expose] public section

open Finset
namespace Folk

theorem low_K {r : ℝ} {N U : ℕ} (hr : 0 < r) (hn : 0 < N) (hu : 0 < U)
    (fit : (U:ℝ) ≤ r^40000*N) {a : Tor} (h : ‖a‖ < 2*(r⁻¹^30000/N)) :
    1 ≤ K U a + 14*r^10000 := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have s := (abs_le.mp (K_lip hu 0 a)).2
  rw [K_zero hu,zero_sub,norm_neg] at s
  have b : 7*U*‖a‖ ≤ 14*r^10000 := by
    calc
      _ ≤ 7*(r^40000*N)*(2*(r⁻¹^30000/N)) := by gcongr
      _ = _ := by
        rw [inv_pow,show r^40000 = r^10000*r^30000 by rw [← pow_add]]
        field_simp
        norm_num
  linarith

theorem short_row {r : ℝ} {N U : ℕ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (hu : 0 < U) (fit : (U:ℝ) ≤ r^40000*N) (W : Plane) (x : ℤ) :
    low (W.μ x) (r⁻¹^30000/N) ≤ (W.J U x).re + 14*r^10000 ∧
    (W.J N x).re ≤ (W.J U x).re + 14*r^10000 := by
  have nn : 0 ≤ 14*r^10000 := by positivity
  rw [W.J_re,W.J_re,low,← Law.ev_ind]
  have h : (W.μ x).ev (fun a => K U a + 14*r^10000) ≤ (W.μ x).ev (K U) + 14*r^10000 :=
    by rw [Law.ev_add]; exact add_le_add le_rfl ((W.μ x).ev_const nn)
  constructor
  · apply le_trans _ h
    apply Law.ev_mono
    intro a _
    split
    · next ha => exact low_K hr hn hu fit ha
    exact add_nonneg (K_nn _ _) nn
  apply le_trans _ h
  apply Law.ev_mono
  intro a _
  by_cases ha : ‖a‖ < 2*(r⁻¹^30000/N)
  · exact (K_le _ _).trans (low_K hr hn hu fit ha)
  have b : r⁻¹^30000/N ≤ ‖a‖ := by linarith [norm_nonneg a]
  linarith [K_far hr sm hn b,K_nn U a,pow_gap hr sm (show 10000 < 50000 by decide),
    pow_pos hr 10000]

theorem low_sq {l c j u e : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (_hc : 0 ≤ c) (hc' : c ≤ 1)
    (a : l ≤ u + e) (b : j ≤ u + e) :
    l^2 ≤ c^2 + 2*(u - c + e + |j-c|) := by
  have p : c-j ≤ |j-c| := by linarith [neg_le_abs (j-c)]
  rcases le_total l c with h|h
  · linarith [pow_le_pow_left₀ hl h 2]
  linarith [abs_nonneg (j-c),mul_le_mul_of_nonneg_right
    (show l+c ≤ 2 by linarith) (sub_nonneg.mpr h)]

theorem move_deviation {N L : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hl : 0 < L) (fit : 2*L ≤ N) (cost : 2*(N:ℝ) ≤ 3*r⁻¹^1000 * L)
    {f : ℤ → ℂ} (flat : variance N f ≤ r^(10^6:ℕ)) :
    av L (fun x => |(f x).re - (av N f).re|) ≤ r^10000 := by
  have h : variance N f ≤ (r^500000)^2 := by rw [← pow_mul]; exact flat
  have hn : 0 < N := by omega
  have cp : 0 ≤ 3*r⁻¹^1000 := by positivity
  have t := av_change (by omega) cp (fun _ m => D_comp hl fit cost m)
    (fun x => norm_nonneg (f x - av N f))
  apply le_trans _ (t.trans (mul_le_mul_of_nonneg_left
    (deviation hn (by positivity) h) cp) |>.trans ?_)
  · apply av_mono
    intro x _
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  rw [mul_assoc,inv_pow,show r^500000 = r^1000 * r^499000 by rw [← pow_add],
    inv_mul_cancel_left₀ (by positivity)]
  linarith [pow_gap hr sm (show 10000 < 499000 by decide),pow_pos hr 499000]

theorem mean_eq (W : Plane) (L T : ℕ) :
    W.mean 1 1 L T = av L (fun x => (W.J T x).re) := by
  rw [av_re]
  simp [Plane.mean]
  rfl

theorem low_average {N L U : ℕ} {W : Plane} {r : ℝ} (t : Tests W N r)
    (eq : shrink N r 1000 = L) (_eq' : shrink N r 40000 = U) :
    av L (fun x => low (W.μ x) (r⁻¹^30000/N)^2) ≤
      (av N (W.J N)).re^2 + r^480 := by
  subst L U
  have hr := t.pos
  have sm := t.small
  obtain ⟨hl,_,fit,cost⟩ := scale_bounds hr sm (show 0 < 1000 by decide)
    (show 1000 < 10^8 by decide) t.large
  obtain ⟨hu,upper,_,_⟩ := scale_bounds hr sm (show 0 < 40000 by decide)
    (show 40000 < 10^8 by decide) t.large
  have hn : 0 < N := by omega
  let c := (av N (W.J N)).re
  have hc : 0 ≤ c := by
    unfold c
    rw [← av_re]
    apply av_nn
    intro x _
    rw [W.J_re]
    exact Law.ev_nn _ fun i _ => K_nn _ _
  have hc' : c ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    exact av_norm_bound hn fun x _ => av_norm_bound hn fun j _ => W.bounded x j
  have d := move_deviation hr sm hl fit cost t.flatJ
  have b := t.stable (shrink N r 1000) (by simp [lengths])
    (shrink N r 40000) (by simp [lengths])
  rw [mean_eq,mean_eq,av_re (N := N) (W.J N)] at b
  let U := shrink N r 40000
  let L := shrink N r 1000
  have h : av L (fun x => low (W.μ x) (r⁻¹^30000/N)^2) ≤
      av L (fun x => c^2 + 2*((W.J U x).re - c + 14*r^10000 + |(W.J N x).re-c|)) := by
    apply av_mono
    intro x _
    have j := short_row hr sm hn hu upper W x
    exact low_sq ((W.μ x).mass_nn _) ((W.μ x).mass_le_one _) hc hc' j.1 j.2
  unfold L U c at h
  rw [av_add,av_const hl,av_left,av_add,av_add,av_sub,av_const hl,av_const hl] at h
  linarith [pow_gap hr sm (show 480 < 500 by decide),pow_gap hr sm (show 480 < 10000 by decide),
    pow_pos hr 480]
#print axioms low_average
end Folk
