module

public import Erdos531FolkmanBounds.Tower4.RoundBudget

/-! REPORT7 §§5.1,5.3. Integer lengths for one-variable steps. -/

@[expose] public section

open Real
namespace Folk

theorem floor_root {S d : ℕ} (hs : 0 < S) (hd : 0 < d)
    (big : 2*(d:ℝ) ≤ logb 2 S) :
    ∃ M : ℕ, 0 < M ∧ (M:ℝ)^d ≤ S ∧ logb 2 S ≤ 2*d*logb 2 M := by
  have u : (0:ℝ) < S := by exact_mod_cast hs
  have v : (0:ℝ) < d := by exact_mod_cast hd
  let x := logb 2 S / (2*d)
  have g : 1 ≤ x := (one_le_div (by positivity)).mpr big
  let y := (2:ℝ)^x
  have p : 2 ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) g
  let M := ⌊y^2⌋₊
  have lo : y ≤ M := by
    have b : y^2 < (M:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith
  have mp : (0:ℝ) < M := by linarith
  refine ⟨M,by exact_mod_cast mp,?_,?_⟩
  · have a : (M:ℝ) ≤ y^2 := Nat.floor_le (sq_nonneg _)
    apply (pow_le_pow_left₀ mp.le a d).trans
    unfold y
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),Nat.cast_mul,Nat.cast_ofNat,
      show x*(2*d) = logb 2 S by unfold x; field_simp]
    exact (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) u).mp le_rfl
  rw [mul_comm (2*(d:ℝ)),← div_le_iff₀ (by positivity),le_logb_iff_rpow_le (by norm_num) mp]
  exact lo

theorem Budget.cost_lower {k b J : ℕ} {η r A : ℝ} (h : Budget k b η r A J) :
    1 ≤ (2:ℝ)^A ∧ r⁻¹^1000 ≤ (2:ℝ)^A ∧ ((2^(2^(100*k^2)):ℕ):ℝ) ≤ (2:ℝ)^A := by
  have p : 0 < A := lt_of_lt_of_le (by positivity) h.minA
  refine ⟨Real.one_le_rpow (by norm_num) p.le,h.inv.trans (exp_majorizes A),?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simpa using h.minA

def searchBound (k M : ℕ) := M^(2*2^(20*k^2))

structure RootStep (k S M : ℕ) (r : ℝ) : Prop where
  pos : 0 < M
  big : 2^(2^(100*k^2)) ≤ searchBound k M
  tiny : (M:ℝ)⁻¹ ≤ r^1000
  fits : (searchBound k M:ℝ)^k*M ≤ r^1000*S
  divisor : logb 2 S ≤ 2*rootCost k*logb 2 M

theorem root_step {k b J S : ℕ} {η r A : ℝ} (h : Budget k b η r A J)
    (hs : 0 < S) (size : (2*rootCost k:ℝ)*2^A ≤ logb 2 S) :
    ∃ M, RootStep k S M r := by
  have hd : 0 < rootCost k := by unfold rootCost; positivity
  obtain ⟨one,inv,large⟩ := h.cost_lower
  obtain ⟨M,p,small,fit⟩ := floor_root hs hd
    ((le_mul_of_one_le_right (by positivity) one).trans size)
  have mp : (0:ℝ) < M := by exact_mod_cast p
  have unit : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from p)
  have low : (2:ℝ)^A ≤ M := by
    have u := le_of_mul_le_mul_left (size.trans fit) (by positivity : 0 < (2:ℝ)*rootCost k)
    exact (u.trans (exp_majorizes _)).trans
      ((le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) mp).mp le_rfl)
  have hr := h.pos
  have tiny : (M:ℝ)⁻¹ ≤ r^1000 := by
    apply (inv_le_comm₀ mp (by positivity)).mpr
    rw [← inv_pow]
    exact inv.trans low
  refine ⟨M,p,?_,tiny,?_,fit⟩
  · exact (show 2^(2^(100*k^2)) ≤ M by exact_mod_cast large.trans low).trans
      (Nat.le_self_pow (by positivity) _)
  apply le_trans _ (mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg S))
  rw [← div_eq_inv_mul,le_div_iff₀ mp]
  unfold searchBound
  rw [Nat.cast_pow,← pow_mul,← pow_succ,← pow_succ]
  exact (pow_le_pow_right₀ unit (root_room h.hk)).trans small

theorem RootStep.approx {k S M w : ℕ} {r : ℝ} (h : RootStep k S M r)
    (hk : 2 ≤ k) (hw : 1 ≤ w) (wk : w ≤ k) (θ : Tor) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ searchBound k M ∧ M*‖(q^w) • θ‖ ≤ r^1000 := by
  obtain ⟨q,m,t⟩ := recurrence k w _ θ hk hw wk h.big
  refine ⟨q,(Finset.mem_Icc.mp m).1,(Finset.mem_Icc.mp m).2,?_⟩
  apply (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg M)).trans
  apply le_trans _ h.tiny
  have p : (0:ℝ) < M := by exact_mod_cast h.pos
  rw [searchBound,Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul p.le,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (2:ℝ)*2^(20*k^2) * (-(1/2^(20*k^2):ℝ)) = -(2:ℝ) by field_simp,
    Real.rpow_neg p.le, Real.rpow_two]
  field_simp
  exact le_rfl
#print axioms root_step
#print axioms RootStep.approx
end Folk
