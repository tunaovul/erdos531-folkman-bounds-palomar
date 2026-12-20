module

public import Erdos531FolkmanBounds.Tower4.Section4

/-! REPORT7 §5.2 line 260. Test the dilated spectrum at the dilated centre. -/

@[expose] public section

open Finset
namespace Folk

theorem spectrum.dilate {μ : Law Tor} {f : ℤ → ℂ} (h : spectrum μ f) (q : ℕ) :
    spectrum (μ.push fun a => q • a) (fun t => f ((q:ℤ)*t)) := by
  intro t
  dsimp only
  rw [h,Law.push_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_comm,mul_smul,natCast_zsmul]

theorem narrow {N M q : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (hm : 0 < M) (small : (q:ℝ)*M ≤ r^(2*10^8:ℕ)*N)
    {z a : Tor} (near : ‖z-a‖ ≤ r⁻¹^10000/N) : ‖q • z - q • a‖ ≤ 1/(16*M) := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have m : (0:ℝ) < M := by exact_mod_cast hm
  have b : 16*r^(2*10^8:ℕ) ≤ r^10000 := by
    exact (mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 1000000)
      (pow_nonneg hr.le _)).trans (pow_gap hr sm (by decide))
  rw [← smul_sub]
  apply (norm_nsmul_le (n := q) (a := z-a)).trans
  apply (mul_le_mul_of_nonneg_left near (Nat.cast_nonneg q)).trans
  rw [inv_pow]
  field_simp
  linarith [mul_le_mul_of_nonneg_right b n.le]

theorem force_cluster {N M q : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (hm : 0 < M) (big : r⁻¹^(10^8:ℕ) ≤ M)
    (small : (q:ℝ)*M ≤ r^(2*10^8:ℕ)*N)
    {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f) {a : Tor}
    (mass : r^5000 ≤ μ.mass (fun z => ‖z-a‖ ≤ r⁻¹^10000/N))
    (flat : variance M (fun t => f ((q:ℤ)*t)) ≤ r^30000) :
    ‖q • a‖ ≤ (Real.sqrt M)⁻¹ := by
  have m : (0:ℝ) < M := by exact_mod_cast hm
  let ν := μ.push fun z => q • z
  let v := q • a
  have h : r^5000 ≤ ν.mass (fun z => ‖z-v‖ ≤ 1/(16*M)) := by
    unfold ν
    rw [Law.push_mass]
    exact mass.trans (μ.mass_mono fun z hz => narrow hr sm hn hm small hz)
  have t := h.trans (small_arc hm v)
  have flat' : variance M (fun t => f ((q:ℤ)*t)) ≤ (r^15000)^2 := by
    rw [← pow_mul]; exact flat
  have b : smooth ν M v ≤ K M v + r^15000 :=
    (hf.dilate q).smooth_le hm (by positivity) flat' v
  by_contra! far
  have p := Real.sqrt_pos.mpr m
  have k : Real.sqrt M ≤ 2*M*‖v‖ := by
    have g := mul_le_mul_of_nonneg_left far.le m.le
    have d : (M:ℝ)*(Real.sqrt M)⁻¹ = Real.sqrt M := by
      rw [← div_eq_mul_inv,div_eq_iff p.ne',← sq,Real.sq_sqrt m.le]
    rw [d] at g
    change Real.sqrt M ≤ (M:ℝ)*‖v‖ at g
    linarith
  have near := K_tail hm p k
  rw [Real.sq_sqrt m.le] at near
  have up : (M:ℝ)⁻¹ ≤ r^15000 := by
    have z := (pow_le_pow_right₀ ((one_le_inv₀ hr).mpr (show r ≤ 1 by linarith))
      (show 15000 ≤ 10^8 by decide)).trans big
    rw [inv_pow] at z
    exact (inv_le_comm₀ m (by positivity)).mpr z
  linarith [pow_gap hr sm (show 5000 < 15000 by decide),pow_pos hr 5000]

theorem forceSlope : ForceSlope := by
  intro W N r a Q P M t sl fit diam flat
  obtain ⟨μ,h,cluster⟩ := sl.1
  have hn : 0 < N := by
    have := t.pos
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < r⁻¹^(10^8:ℕ)) t.large)
  have hm : 0 < M := by
    have := t.pos
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < r⁻¹^(10^8:ℕ)) fit.2.2.2)
  exact force_cluster t.pos t.small hn hm fit.2.2.2 diam h cluster flat

theorem slice_gain : SliceGain := sliceGain section3 forceSlope section4
#print axioms forceSlope
#print axioms slice_gain
end Folk
