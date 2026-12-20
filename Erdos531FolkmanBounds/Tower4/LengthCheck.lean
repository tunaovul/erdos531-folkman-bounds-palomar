module

public import Erdos531FolkmanBounds.Tower4.ForceSlope

/-! REPORT7 §5.3 lines 264–268. Compare powers directly, so the
inequalities do not need real logarithms. -/

@[expose] public section

noncomputable section
namespace Folk

def param (k b : ℕ) (η : ℝ) := (2:ℝ)^(100*k^2)*b/η

theorem param_size {k b : ℕ} {η : ℝ} (hk : 2 ≤ k) (hb : 1 ≤ b)
    (he : 0 < η) (hs : η ≤ 1/2^20) :
    4 ≤ param k b η ∧ 300*(b:ℝ)*k^2 ≤ param k b η ∧
      (2:ℝ)^(100*k^2) ≤ param k b η := by
  have p : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have q : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have g : 100*(k:ℝ)^2 ≤ (2:ℝ)^(100*k^2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 100*k^2)).le
  have j : 300*(b:ℝ)*k^2 ≤ param k b η := by
    rw [param,le_div_iff₀ he]
    have a : η ≤ 1/3 := by linarith
    apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 300*(b:ℝ)*k^2)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg b))
    exact le_of_eq (by ring)
  have t : 4 ≤ 300*(b:ℝ)*k^2 := by
    have m := pow_le_pow_left₀ (by norm_num) q 2
    linarith [mul_le_mul p m (by norm_num) (by positivity)]
  refine ⟨t.trans j,j,?_⟩
  rw [param,le_div_iff₀ he]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem round_inverse {k b : ℕ} {η : ℝ} (hb : 1 ≤ b) (he : 0 < η) :
    (roundR k b η)⁻¹ ≤ param k b η ^ 10 := by
  rw [roundR,← inv_pow,inv_div,param]
  apply pow_le_pow_left₀ (by positivity)
  gcongr
  · norm_num
  · omega

theorem recursive_param {k b : ℕ} {η : ℝ} (hk : 2 ≤ k) (hb : 1 ≤ b)
    (he : 0 < η) (hs : η ≤ 1/2^20) :
    param k (100*b*k^2) ((roundR k b η)^(2*10^8:ℕ)) ≤ param k b η ^ (4*10^9:ℕ) := by
  let X := param k b η
  obtain ⟨u,v,w⟩ := param_size hk hb he hs
  have one : 1 ≤ X := le_trans (by norm_num) u
  have num : (2:ℝ)^(100*k^2)*(↑(100*b*k^2 : ℕ) : ℝ) ≤ X^2 := by
    push_cast
    rw [sq X]
    apply mul_le_mul w _ (by positivity) (by linarith)
    unfold X
    linarith [show 0 ≤ (b:ℝ)*k^2 by positivity]
  change _ / _ ≤ _
  rw [div_eq_mul_inv,← inv_pow]
  have p : 0 < roundR k b η := by unfold roundR; positivity
  apply (mul_le_mul num (pow_le_pow_left₀ (by positivity) (round_inverse (k := k) hb he)
    (2*10^8:ℕ)) (by positivity) (sq_nonneg _)).trans
  unfold X
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ one (by decide)

theorem rounds_le {k b : ℕ} {η : ℝ} (hk : 2 ≤ k) (hb : 1 ≤ b)
    (he : 0 < η) (hs : η ≤ 1/2^20) :
    (rounds k b η : ℝ) ≤ param k b η ^ (2*10^8:ℕ) := by
  let X := param k b η
  obtain ⟨u,v,_⟩ := param_size hk hb he hs
  have one : 1 ≤ X := le_trans (by norm_num) u
  have p : 0 < roundR k b η := by unfold roundR; positivity
  let n := 1+10*(10^7:ℕ)
  have j : 300*(b:ℝ)*k^2 / (roundR k b η)^(10^7:ℕ) ≤ X^n := by
    rw [div_eq_mul_inv,← inv_pow]
    apply (mul_le_mul v (pow_le_pow_left₀ (by positivity) (round_inverse (k := k) hb he)
      (10^7:ℕ)) (by positivity) (show 0 ≤ param k b η by linarith)).trans
    unfold X n
    rw [← pow_mul,pow_add,pow_one]
  unfold rounds
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  apply le_trans _ (pow_le_pow_right₀ one (by decide : n+1 ≤ 2*10^8))
  rw [pow_succ X n]
  change 4 ≤ X at u
  apply (add_le_add j (one_le_pow₀ (n := n) one)).trans
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)

theorem lengthCheck : LengthCheck := by
  intro k d b η hk hd hdk hb he hs A a
  let X := param k b η
  let n := (10^12:ℕ)^d
  have eq : A = X^(n*10^12) := by
    unfold A exponentA X param n
    rw [pow_succ (10^12:ℕ) d]
  obtain ⟨g,v,-⟩ := param_size hk hb he hs
  change 4 ≤ X at g
  have u : 1 ≤ X := by linarith
  have big : 0 < n := by unfold n; positivity
  have bn : 1 ≤ 4*10^9*n := by omega
  have aeq : a^10 = A := by
    unfold a
    rw [← Real.rpow_natCast,← Real.rpow_mul (by rw [eq]; positivity)]
    norm_num
  have lower : X^(4*10^9*n) ≤ a := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0)
      (by unfold a; rw [eq]; positivity)
    rw [aeq,eq,← pow_mul]
    exact pow_le_pow_right₀ u (by omega)
  constructor
  · unfold exponentA
    rw [Nat.sub_add_cancel hd]
    change (param k (100*b*k^2) ((roundR k b η)^(2*10^8:ℕ)))^n ≤ a
    have nonneg : 0 ≤ param k (100*b*k^2) ((roundR k b η)^(2*10^8:ℕ)) :=
      by unfold param roundR; positivity
    apply (pow_le_pow_left₀ nonneg (recursive_param hk hb he hs) n).trans
    rw [← pow_mul]
    exact lower
  have xa : X ≤ a := (pow_one X).symm.le.trans ((pow_le_pow_right₀ u bn).trans lower)
  have aa := g.trans xa
  have j := (rounds_le hk hb he hs).trans ((pow_le_pow_right₀ u
    (by omega : 2*10^8 ≤ 4*10^9*n)).trans lower)
  have m : 100*(k:ℝ)^2 ≤ a := by
    have q : 1 ≤ (b:ℝ) := by exact_mod_cast hb
    have w := v.trans xa
    linarith [mul_le_mul_of_nonneg_right q (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
  have p : 16*a^2 ≤ a^10 := by
    have z : 16 ≤ a^8 := by
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) aa 8)
      norm_num
    exact (mul_le_mul_of_nonneg_right z (sq_nonneg a)).trans_eq (by rw [← pow_add])
  rw [← aeq]
  have c := mul_le_mul j (by linarith : 100*(k:ℝ)^2+2*a ≤ 3*a)
    (by positivity) (by linarith)
  nlinarith
#print axioms lengthCheck
end Folk
