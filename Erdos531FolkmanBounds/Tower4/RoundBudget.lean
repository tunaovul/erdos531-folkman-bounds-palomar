module

public import Erdos531FolkmanBounds.Tower4.OneGain

/-! REPORT7 §5.3. Consequences of the explicit parameters for iteration. -/

@[expose] public section

noncomputable section
open Real
namespace Folk

theorem exp_majorizes (a : ℝ) : a ≤ (2:ℝ)^a := by
  by_cases h : a < 0
  · exact h.le.trans (by positivity)
  let n := ⌊a⌋₊
  have e : (n:ℝ) ≤ a := Nat.floor_le (le_of_not_gt h)
  calc
    _ ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one a).le
    _ ≤ (2:ℝ)^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) e

structure Budget (k b : ℕ) (η r A : ℝ) (J : ℕ) : Prop where
  hk : 2 ≤ k
  hb : 1 ≤ b
  pos : 0 < r
  small : r ≤ 1/2^30
  gap : 4*r ≤ η
  family : b*r ≤ 1
  rounds : 300*b*k^2 ≤ J*r^(10^7:ℕ)
  jp : 1 ≤ J
  minA : (2:ℝ)^(100*k^2) ≤ A
  inv : r⁻¹^1000 ≤ A
  room : J*(100*(k:ℝ)^2) ≤ A

theorem budget {k b d : ℕ} {η : ℝ} (hk : 2 ≤ k) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (dk : d ≤ k) (he : 0 < η) (hs : η ≤ 1/2^20) :
    Budget k b η (roundR k b η) (exponentA k d b η) (rounds k b η) := by
  let r := roundR k b η
  let A := exponentA k d b η
  let J := rounds k b η
  have p : 0 < r := by unfold r roundR; positivity
  have q : (1:ℝ) ≤ b := by exact_mod_cast hb
  have u : η ≤ 1 := by linarith
  have h : (2:ℝ)^30 ≤ 2^(50*k^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have div : η / ((2:ℝ)^(50*k^2)*b) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    linarith [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (2:ℝ)^(50*k^2))]
  have rle : r ≤ η / ((2:ℝ)^(50*k^2)*b) := by
    exact (pow_le_pow_of_le_one (by positivity) div (by decide : 1 ≤ 10)).trans (pow_one _).le
  rw [le_div_iff₀ (by positivity)] at rle
  have t : 2^30*r*(b:ℝ) ≤ η := by
    apply le_trans _ rle
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r*b)]
  have e : 2^30*r ≤ η := by
    linarith [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2^30*r)]
  have jr : 300*(b:ℝ)*k^2 ≤ J*r^(10^7:ℕ) := by
    rw [← div_le_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have jp : 1 ≤ J := by
    by_contra! hz
    have z : J = 0 := by omega
    rw [z,Nat.cast_zero,zero_mul] at jr
    exact (by positivity : 0 < 300*(b:ℝ)*k^2).not_ge jr
  obtain ⟨x,_,y⟩ := param_size hk hb he hs
  have n : 10000 ≤ (10^12:ℕ)^(d+1) :=
    le_trans (by decide : 10000 ≤ 10^12) (Nat.le_self_pow (by omega) _)
  have a : param k b η^10000 ≤ A :=
    pow_le_pow_right₀ (by linarith : 1 ≤ param k b η) n
  have m : (2:ℝ)^(100*k^2) ≤ A :=
    y.trans (((pow_one _).symm.le.trans (pow_le_pow_right₀
      (by linarith : 1 ≤ param k b η) (by decide : 1 ≤ 10000))).trans a)
  refine ⟨hk,hb,p,?_,?_,?_,jr,jp,m,?_,?_⟩
  · change r ≤ _
    linarith
  · change 4*r ≤ _
    linarith
  · change _ * r ≤ _
    linarith [mul_nonneg (Nat.cast_nonneg b) p.le]
  · have g := pow_le_pow_left₀ (inv_nonneg.mpr p.le) (round_inverse (k := k) hb he) 1000
    rw [← pow_mul] at g
    exact g.trans a
  change (J:ℝ)*(100*(k:ℝ)^2) ≤ A
  have g : 3 + (J:ℝ)*(100*(k:ℝ)^2 + 2*A^((1:ℝ)/10)) < A/2 :=
    (lengthCheck k d b η hk hd dk hb he hs).2
  have ap : 0 < A := lt_of_lt_of_le (by positivity) m
  linarith [mul_nonneg (Nat.cast_nonneg J) (by positivity : 0 ≤ A^((1:ℝ)/10))]

def rootCost (k : ℕ) := 2^(30*k^2)

theorem base_cost {k b J : ℕ} {η r A : ℝ} (h : Budget k b η r A J) :
    ((2:ℝ)*rootCost k)^(J+1) ≤ (2:ℝ)^A := by
  have m : ((2:ℝ)*rootCost k) = 2^(30*k^2+1) := by
    unfold rootCost
    push_cast
    rw [pow_succ (2:ℝ) (30*k^2),mul_comm]
  rw [m,← pow_mul,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have j : (1:ℝ) ≤ J := by exact_mod_cast h.jp
  have u : (2:ℝ) ≤ k := by exact_mod_cast h.hk
  apply le_trans _ h.room
  have e : 30*(k:ℝ)^2 + 1 ≤ 50*(k:ℝ)^2 := by nlinarith
  linarith [mul_le_mul e (by linarith : (J:ℝ)+1 ≤ 2*J) (by positivity) (by positivity)]

theorem root_room {k : ℕ} (hk : 2 ≤ k) :
    2 * 2^(20*k^2)*k + 2 ≤ rootCost k := by
  have g : k ≤ 2^k := Nat.lt_two_pow_self.le
  let G := 2^(20*k^2)
  have ge : 1 ≤ G := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 4*G*2^k := by
      have b := Nat.mul_le_mul_left (2*G) g
      have j := Nat.mul_le_mul_left G (show 1 ≤ 2^k from Nat.one_le_pow _ _ (by decide))
      change 2*G*k + 2 ≤ _
      nlinarith
    _ = 2^(2+20*k^2+k) := by unfold G; rw [pow_add,pow_add];rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
#print axioms budget
#print axioms base_cost
end Folk
