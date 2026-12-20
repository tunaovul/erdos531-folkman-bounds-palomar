module

public import Erdos531FolkmanBounds.Tower4.Families

/-! REPORT7 §5 lines 225–233. Numerical margins for changing the monitors. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k b n : ℕ} {r η : ℝ}

structure Margins (k b : ℕ) (η r : ℝ) : Prop where
  hk : 2 ≤ k
  hb : 1 ≤ b
  pos : 0 < r
  small : r ≤ 1/2^30
  gap : 200*k*r ≤ η
  recSmall : tol r ≤ 1 / 2^20
  recLe : tol r ≤ η
  err : (2*k+22)*ζr r ≤ τr r
  total : 12*b*k*((2*k+22)*ζr r) ≤ τr r/2

theorem pow_slack (hk : 2 ≤ k) : 1000*(k:ℝ)^2 ≤ 2^(50*k^2) := by
  have h : 10 + k^2 ≤ 50*k^2 := by nlinarith
  have e : (k:ℝ)^2 ≤ 2^(k^2) := by exact_mod_cast (Nat.lt_two_pow_self (n := k^2)).le
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
  rw [pow_add]
  linarith [sq_nonneg (k:ℝ)]

theorem margins (hk : 2 ≤ k) (hb : 1 ≤ b) (he : 0 < η) (hs : η ≤ 1/2^20) :
    Margins k b η (roundR k b η) := by
  let r := roundR k b η
  have h := budget hk hb (d := 1) le_rfl (by omega) he hs
  have p : 0 < r := h.pos
  have m : r ≤ 1/2^30 := h.small
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have u : 1000*(b:ℝ)*k^2*r ≤ η := by
    have t : η / ((2:ℝ)^(50*k^2)*b) ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      nlinarith [pow_slack hk,one_le_pow₀ (n := 50*k^2) (show (1:ℝ) ≤ 2 by norm_num)]
    have g : r ≤ η / ((2:ℝ)^(50*k^2)*b) :=
      (pow_le_pow_of_le_one (by positivity) t (by decide : 1 ≤ 10)).trans (pow_one _).le
    rw [le_div_iff₀ (by positivity)] at g
    linarith [mul_le_mul_of_nonneg_right (pow_slack hk) (by positivity : 0 ≤ b*r)]
  have w : 200*(k:ℝ)*r ≤ η := by
    have v := mul_le_mul_of_nonneg_right b1 (sq_nonneg (k:ℝ))
    have a : 200*(k:ℝ) ≤ 1000*b*k^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right a p.le).trans u
  have c : tol r ≤ η := by
    have t : tol r ≤ r := (pow_le_pow_of_le_one p.le (by linarith : r ≤ 1)
      (by decide : 1 ≤ 2*10^8)).trans (pow_one _).le
    exact t.trans (by linarith [show 4*r ≤ η from h.gap])
  have z : ζr r ≤ r * τr r := by
    unfold ζr τr
    rw [← pow_succ']
    exact pow_le_pow_of_le_one p.le (by linarith) (by decide)
  have y : 2*(k:ℝ)+22 ≤ 13*k := by linarith
  have a : (2*(k:ℝ)+22)*r ≤ 1 := by linarith [mul_le_mul_of_nonneg_right y p.le]
  have f : 12*(b:ℝ)*k*((2*k+22)*r) ≤ 1/2 := by
    have v := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ b*k*r)
    linarith [show (0:ℝ) ≤ b*k^2*r by positivity]
  have t : 0 ≤ τr r := by unfold τr; positivity
  have e := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*(k:ℝ)+22)
  refine ⟨hk,hb,p,m,w,c.trans hs,c,?_,?_⟩
  · change (2*(k:ℝ)+22)*ζr r ≤ τr r
    linarith [mul_le_mul_of_nonneg_right a t]
  change 12*(b:ℝ)*k*((2*k+22)*ζr r) ≤ τr r/2
  linarith [mul_le_mul_of_nonneg_right f t,
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 12*(b:ℝ)*k)]

theorem Margins.input (h : Margins k b η r) (nk : n+2 ≤ k) :
    (↑(n+2:ℕ):ℝ)*(200*r) ≤ η := by
  apply le_trans _ h.gap
  have p := h.pos
  linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast nk : (↑(n+2:ℕ):ℝ) ≤ k) p.le]
#print axioms margins
end Folk
