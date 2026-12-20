module

public import Erdos531FolkmanBounds.Tower4.Spacing

/-! REPORT7 §4. Floor, diameter and no-wrap estimates for (7). -/

@[expose] public section

namespace Folk

theorem tenth_power (M : ℕ) : ((M:ℝ)^((1:ℝ)/10))^10 = M := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem tenth_bounds {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30) {M : ℕ}
    (large : r⁻¹^(10^8:ℕ) ≤ M) :
    r⁻¹^2000 ≤ mLen M ∧ mLen M ≤ M ∧ (mLen M:ℝ)^2 * (Real.sqrt M)⁻¹ ≤ r^400 := by
  let x := (M:ℝ)^((1:ℝ)/10)
  let m := mLen M
  have u : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (by linarith)
  have xn : r⁻¹^2001 ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by unfold x; positivity)
    unfold x
    rw [tenth_power,← pow_mul]
    exact (pow_le_pow_right₀ u (by decide : 2001*10 ≤ 10^8)).trans large
  have big : r⁻¹^2000 ≤ m := by
    have a : x < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [inv_gap hr sm (show 2000 < 2001 by decide),
      one_le_pow₀ (n := 2000) u]
  have mf : (m:ℝ) ≤ x := Nat.floor_le (by positivity)
  have mp : 1 ≤ (m:ℝ) := (one_le_pow₀ u).trans big
  have ten : (m:ℝ)^10 ≤ M := (pow_le_pow_left₀ (Nat.cast_nonneg _) mf 10).trans_eq
    (tenth_power M)
  have bound : (m:ℝ) ≤ M :=
    (pow_one (m:ℝ)).symm.le.trans ((pow_le_pow_right₀ mp (by decide : 1 ≤ 10)).trans ten)
  refine ⟨big,by exact_mod_cast bound,?_⟩
  have lower : (m:ℝ)^5 ≤ Real.sqrt M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ten
  have p : 0 < (M:ℝ) := by linarith
  have j : r⁻¹^400 ≤ (m:ℝ)^3 :=
    ((pow_le_pow_right₀ u (by decide : 400 ≤ 2000)).trans big).trans
      ((pow_one (m:ℝ)).symm.le.trans (pow_le_pow_right₀ mp (by decide)))
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at j
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity))
  change (m:ℝ)^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left j (sq_nonneg (m:ℝ))]

theorem axis_room {N L : ℕ} {r : ℝ} (s : AxisScale N L r)
    (hr : 0 < r) (sm : r ≤ 1/2^30) :
    r⁻¹^130 * (r^(10^7:ℕ)*N) ≤ r^1000*L := by
  have h := mul_le_mul_of_nonneg_right s.lower (pow_nonneg hr.le 20000)
  rw [mul_right_comm (3*r⁻¹^20000),mul_assoc 3,inv_pow,inv_mul_cancel₀ (by positivity)] at h
  have b : r^(10^7:ℕ) ≤ r^130*(r^1000*r^20000/2) := by
    have k := pow_gap hr sm (by decide : 130+(1000+20000) < 10^7)
    rw [pow_add,pow_add] at k
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 1000000)
      (pow_nonneg hr.le _)).trans k
  calc
    _ ≤ r⁻¹^130 * ((r^130*(r^1000*r^20000/2))*N) := by gcongr
    _ = r^1000*((N:ℝ)*r^20000/2) := by rw [inv_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)

theorem step_room {N L M q p : ℕ} {r : ℝ} (s : AxisScale N L r)
    (hr : 0 < r) (sm : r ≤ 1/2^30) (fit : StepFits q p M N r)
    {k n : ℕ} (hk : k ≤ max q p) (hn : n ≤ M) :
    r⁻¹^130 * ((k:ℝ)*n) ≤ r^1000*L := by
  apply le_trans _ (axis_room s hr sm)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ fit.2.2.1
  exact_mod_cast Nat.mul_le_mul hk hn

theorem hit_tiny {T m : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (ht : 0 < T) (room : (m:ℝ) ≤ r^1000*T) :
    m*(r⁻¹^200/T) ≤ 1/4 := by
  have t : (0:ℝ) < T := by exact_mod_cast ht
  calc
    _ ≤ (r^1000*T)*(r⁻¹^200/T) := by gcongr
    _ = r^800 := by
      rw [inv_pow,show r^1000 = r^800*r^200 by rw [← pow_add]]
      field_simp
    _ ≤ _ := by
      have h := pow_gap hr sm (show 0 < 800 by decide)
      rw [pow_zero] at h
      linarith

theorem step_phase {a : Tor} {m n M p q : ℕ} {r : ℝ}
    (mn : n ≤ m) (bound : (m:ℝ)^2 * (Real.sqrt M)⁻¹ ≤ r^400)
    (h : ‖(q*p) • a‖ ≤ (Real.sqrt M)⁻¹) {x : ℤ} (hx : x ∈ box m) :
    n*‖p • (((q:ℤ)*x) • a)‖ ≤ r^400 := by
  have b : |(x:ℝ)| ≤ m := by rw [abs_le]; rw [box,Finset.mem_Icc] at hx; exact_mod_cast hx
  rw [mul_comm (q:ℤ),mul_smul,natCast_zsmul,smul_comm p x,smul_comm p q,← mul_smul]
  apply le_trans _ bound
  calc
    _ ≤ n*(|(x:ℝ)| * (Real.sqrt M)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))
    _ ≤ _ := by rw [sq,mul_assoc]; gcongr
#print axioms tenth_bounds
#print axioms step_room
end Folk
