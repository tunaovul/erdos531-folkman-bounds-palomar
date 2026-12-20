module

public import Erdos531FolkmanBounds.Tower4.Recurrence

/-! REPORT7 §5.1 line 243. Use the weighted deficit
(1-K(a))K(a-b) in place of a sharp arc cutoff. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

theorem spectrum.average {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f) (N : ℕ) :
    av N f = (μ.ev (K N) : ℂ) := by
  have h := hf.modMean_eq N 0
  simpa [modMean,smooth,Law.ev] using h

theorem spectrum.second {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f) (N : ℕ) :
    av N (fun x => ‖f x‖^2) = μ.ev (fun b => smooth μ N b) := by
  have eq : wave μ id (fun _ => 1) = f := by
    funext x
    rw [hf x]
    simp [wave]
  have e := wave_sq μ id (fun _ => 1) N
  rw [eq,Complex.re_sum] at e
  apply e.trans
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [hf.modMean_eq]
  simp

def boost (μ : Law Tor) (N : ℕ) (b : Tor) :=
  μ.ev fun a => (1-K N a)*K N (a-b)

theorem covariance {N : ℕ} (hn : 0 < N) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1)
    (a b : Tor) :
    K N (a-b) ≤ K N b * K N a + 3*r + (r^2)⁻¹ * ((1-K N a)*K N (a-b)) := by
  have u := K_le N a
  have p := K_nn N (a-b)
  have nn := mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) (mul_nonneg (sub_nonneg.mpr u) p)
  by_cases h : 1-K N a ≤ r^2
  · have t := K_cont hn a b
    rw [sq_abs] at t
    have g : K N (a-b)-K N b ≤ 2*r := by nlinarith
    have k := mul_le_of_le_one_left (sub_nonneg.mpr u) (K_le N b)
    nlinarith
  have g : 1 ≤ (r^2)⁻¹*(1-K N a) := by
    rw [← div_eq_inv_mul,one_le_div (by positivity)]
    exact le_of_not_ge h
  linarith [mul_nonneg (K_nn N b) (K_nn N a),mul_le_mul_of_nonneg_right g p]

theorem find_boost {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f)
    {N : ℕ} (hn : 0 < N) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1)
    (var : 4*r < variance N f) : ∃ b : Tor, r^3 < boost μ N b := by
  by_contra! h
  have row (b : Tor) : smooth μ N b ≤ μ.ev (K N)*K N b + 4*r := by
    have t := μ.ev_mono (fun a _ => covariance hn hr sm a b)
    rw [Law.ev_add,Law.ev_add,Law.ev_mul,Law.ev_mul _ ((r^2)⁻¹)] at t
    have k := mul_le_mul_of_nonneg_left (h b) (by positivity : 0 ≤ (r^2)⁻¹)
    rw [show r^3 = r^2*r by ring,inv_mul_cancel_left₀ (by positivity)] at k
    unfold boost at k
    unfold smooth
    change μ.ev (fun a => K N (a-b)) ≤ _
    linarith [μ.ev_const (by positivity : 0 ≤ 3*r)]
  have t := μ.ev_mono (fun b _ => row b)
  rw [Law.ev_add,Law.ev_mul] at t
  rw [variance,hf.second,hf.average,Complex.norm_real,Real.norm_eq_abs,sq_abs] at var
  linarith [μ.ev_const (by positivity : 0 ≤ 4*r)]

theorem boost_point {N M p : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000*N)
    (a b : Tor) (tiny : M*‖p • b‖ ≤ r^400) :
    K N a + (1-K N a)*K N (a-b) ≤ K M (p • a) + r^300 := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have h₁ := pow_gap hr sm (show 300 < 400 by decide)
  have h₂ := pow_gap hr sm (show 300 < 500 by decide)
  have h₃ := pow_pos hr 300
  by_cases close : ‖a-b‖ ≤ r⁻¹^500/N
  · have k : M*‖p • (a-b)‖ ≤ r^500 := by
      calc
        _ ≤ M*((p:ℝ)*‖a-b‖) := mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity)
        _ = (p:ℝ)*M*‖a-b‖ := by ring
        _ ≤ (r^1000*N)*(r⁻¹^500/N) := by gcongr
        _ = _ := by
          rw [inv_pow,show r^1000 = r^500*r^500 by rw [← pow_add]]
          field_simp
    rw [smul_sub] at k
    have g := norm_add_le (p • a-p • b) (p • b)
    rw [sub_add_cancel] at g
    have t := (abs_le.mp (K_lip hm 0 (p • a))).2
    rw [K_zero hm,zero_sub,norm_neg] at t
    linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg M),
      mul_le_of_le_one_right (sub_nonneg.mpr (K_le N a)) (K_le N (a-b))]
  have far := lt_of_not_ge close
  rw [div_lt_iff₀ n] at far
  have k := K_tail hn (by positivity : 0 < r⁻¹^500)
    (by linarith [mul_nonneg n.le (norm_nonneg (a-b))] : r⁻¹^500 ≤ 2*N*‖a-b‖)
  rw [← pow_mul,inv_pow,inv_inv] at k
  linarith [kernel_compare hr sm hn hm fit a,penalty_nn N a,
    mul_nonneg (K_nn N a) (K_nn N (a-b)),pow_gap hr sm (show 300 < 490 by decide),
    pow_gap hr sm (show 300 < 500*2 by decide)]

theorem one_gain {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f)
    {N M p : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000*N)
    {b : Tor} (boosted : r^3 < boost μ N b) (tiny : M*‖p • b‖ ≤ r^400) :
    (av N f).re + r^3 ≤ (av M (fun x => f (p*x))).re + r^300 := by
  have h := μ.ev_mono fun a _ => boost_point hr sm hn hm fit a b tiny
  rw [Law.ev_add,Law.ev_add] at h
  rw [hf.average,(hf.dilate p).average,Complex.ofReal_re,Complex.ofReal_re]
  have e : (μ.push fun a => p • a).ev (K M) = μ.ev (fun a => K M (p • a)) := by
    rw [Law.ev,Law.ev,← sum_fiberwise_of_maps_to (g := fun a : Tor => p • a)
      (t := μ.supp.image (fun a => p • a)) (fun a ha => mem_image_of_mem _ ha)]
    apply sum_congr rfl
    intro a _
    change (∑ z ∈ μ.supp with p • z = a, μ.wt z)*K M a = _
    rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [e]
  unfold boost at boosted
  linarith [μ.ev_const (by positivity : 0 ≤ r^300)]
#print axioms find_boost
#print axioms one_gain
end Folk
