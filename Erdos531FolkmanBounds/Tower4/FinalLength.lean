module

public import Erdos531FolkmanBounds.Tower4.Monitor

/-! REPORT7 §5.3. The final scale can be chosen by flooring the
twentieth root, uniformly in the last common step. -/

@[expose] public section

noncomputable section
open Real Finset
namespace Folk
variable {k b J M L : ℕ} {η r A : ℝ}

def reserve (k : ℕ) := (2:ℝ)^(100*k^2)

theorem reserve_lb (hk : 2 ≤ k) : 40*(10:ℝ)^9*k ≤ reserve k := by
  have a : 36+k ≤ 100*k^2 := by nlinarith
  have b : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a)
  rw [pow_add]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem reserve_big (hk : 2 ≤ k) : 40 ≤ reserve k := by
  have t : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith [reserve_lb hk]

theorem reserve_length (h : Budget k b η r A J) (hl : 0 < L)
    (big : reserve k*2^A ≤ 40*logb 2 L) : r⁻¹^(10^9*k) ≤ L := by
  have hr := h.pos
  have u := h.small
  have inv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (by linarith)
  have a : r⁻¹ ≤ (2:ℝ)^A := (pow_one _).symm.le.trans
    ((pow_le_pow_right₀ inv (by decide : 1 ≤ 1000)).trans h.cost_lower.2.1)
  apply (pow_le_pow_left₀ (by positivity) a (10^9*k)).trans
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<L)).mp
  push_cast
  have v := (mul_le_mul_of_nonneg_right (reserve_lb h.hk)
    (by positivity : 0 ≤ (2:ℝ)^A)).trans big
  linarith [mul_le_mul_of_nonneg_right (exp_majorizes A) (Nat.cast_nonneg (α := ℝ) k)]

theorem last_diameter (h : Budget k b η r A J) (hl : 0 < L)
    (big : r⁻¹^(10^9*k) ≤ L) (pow : (L:ℝ)^20 ≤ M)
    (l : ℕ) (mem : l ∈ options r) : Fits k l (middle M r) L (ζr r) := by
  have hr := h.pos
  have hk := h.hk
  have sm := h.small
  have inv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (by linarith)
  obtain ⟨lp,le⟩ := mem_Icc.mp mem
  have ls : (l:ℝ) ≤ r⁻¹^300 := (Nat.le_floor_iff (by positivity)).mp le
  have lo : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from hl)
  have m : (L:ℝ)^2 ≤ mLen M := by
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    apply Nat.le_floor
    rw [Nat.cast_pow]
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
    rw [tenth_power,← pow_mul]
    exact pow
  have ms : r⁻¹^2000 ≤ mLen M :=
    (pow_le_pow_right₀ inv (by omega : 2000 ≤ 10^9*k)).trans
      (big.trans ((by nlinarith : (L:ℝ) ≤ (L:ℝ)^2).trans m))
  obtain ⟨mp,_,_,low⟩ := scale_bounds hr sm (by decide : 0 < 1000) (by decide) ms
  have u : 2*(l:ℝ)^k ≤ r^(10^8+1000:ℕ)*L := by
    rw [mul_comm (r^_),← div_le_iff₀ (by positivity),div_eq_mul_inv,← inv_pow]
    apply le_trans _ big
    apply le_trans _ (inv_gap hr sm (show 300*k+(10^8+1000) < 10^9*k by omega))
    rw [pow_add r⁻¹ (300*k), pow_mul,← mul_assoc (1000000:ℝ)]
    gcongr
    norm_num
  have t : r^1000*mLen M ≤ 2*middle M r := by
    have v := mul_le_mul_of_nonneg_right low (pow_nonneg hr.le 1000)
    rw [mul_right_comm (3*r⁻¹^1000),mul_assoc 3,inv_pow,inv_mul_cancel₀ (by positivity)] at v
    unfold middle
    linarith [Nat.cast_nonneg (α := ℝ) (shrink (mLen M) r 1000)]
  refine ⟨mp,hl,lp,by unfold ζr; positivity,?_⟩
  have z := (mul_le_mul_of_nonneg_left m (pow_nonneg hr.le 1000)).trans t
  rw [pow_add] at u
  unfold ζr
  linarith [mul_le_mul_of_nonneg_left z (pow_nonneg hr.le (10^8)),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg L)]

theorem final_length (h : Budget k b η r A J) (hm : 0 < M)
    (big : reserve k*2^A ≤ logb 2 M) :
    ∃ L : ℕ, 0 < L ∧ logb 2 M ≤ 40*logb 2 L ∧
      ∀ l ∈ options r, Fits k l (middle M r) L (ζr r) := by
  have t := (le_mul_of_one_le_right (by unfold reserve; positivity) h.cost_lower.1).trans big
  have a := (reserve_big h.hk).trans t
  obtain ⟨L,hl,p,f⟩ := floor_root hm (by decide : 0 < 20) (by norm_num; exact a)
  norm_num at f
  exact ⟨L,hl,f,last_diameter h hl (reserve_length h hl (big.trans f)) p⟩
#print axioms final_length
end Folk
