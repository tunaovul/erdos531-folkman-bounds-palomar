module

public import Erdos531FolkmanBounds.Tower4.Potential

/-! REPORT7 §5.1 line 243, including the preliminary shrink. -/

@[expose] public section

open Real
namespace Folk

theorem log_finish {N S : ℕ} (hn : 0 < N) (hs : 0 < S) {D C : ℝ}
    (cost : D ≤ C) (fit : logb 2 N ≤ D*logb 2 S) : (N:ℝ) ≤ (S:ℝ)^C := by
  have s : (0:ℝ) < S := by exact_mod_cast hs
  have u : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S from hs)
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos s]
  exact fit.trans (mul_le_mul_of_nonneg_right cost (Real.logb_nonneg (by norm_num) u))

theorem iter_room {J j : ℕ} {C D s n : ℝ} (unit : 1 ≤ D) (p : 0 < C)
    (total : D^(J+1) ≤ C) (initial : C^2 ≤ n)
    (hj : j ≤ J) (spent : n ≤ D^j * s) : D*C ≤ s := by
  have q : 0 < D := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos q j)
  rw [← mul_assoc,← pow_succ]
  have t := (pow_le_pow_right₀ unit (Nat.succ_le_succ hj)).trans total
  exact (mul_le_mul_of_nonneg_right t p.le).trans ((sq C).symm.le.trans (initial.trans spent))

theorem baseFlat : BaseFlat := by
  intro k hk b N η F hb he hs big
  let r := roundR k b η
  let J := rounds k b η
  let A := exponentA k 1 b η
  let C := (2:ℝ)^A
  let D := (2:ℝ)*rootCost k
  have h : Budget k b η r A J := budget hk hb le_rfl (by omega) he hs
  change C^2 ≤ logb 2 N at big
  have cp : 0 < C := by unfold C; positivity
  have unit : 1 ≤ D := by
    have u : 1 ≤ rootCost k := Nat.one_le_pow _ _ (by decide)
    have t : (1:ℝ) ≤ rootCost k := by exact_mod_cast u
    unfold D
    linarith
  have hn : 0 < N := by
    by_contra! bad
    have n : N = 0 := by omega
    rw [n,Nat.cast_zero,Real.logb_zero] at big
    exact (sq_pos_of_pos cp).not_ge big
  have bound : D^(J+1) ≤ C := base_cost h
  by_contra! fail
  have run (j : ℕ) (hj : j ≤ J) :
      ∃ q S : ℕ, 0 < q ∧ 0 < S ∧ logb 2 N ≤ D^(j+1) * logb 2 S ∧
        (q:ℝ)^k*S ≤ η*N ∧ (j:ℝ)*r^4 ≤ potential F q S := by
    induction j with
    | zero =>
      have size := iter_room unit cp bound big (Nat.zero_le J)
        (s := logb 2 N) (by simp)
      obtain ⟨S,step⟩ := root_step h hn size
      refine ⟨1, S, Nat.one_pos, step.pos, ?_, ?_, ?_⟩
      · rw [pow_one]
        exact step.divisor
      · have u : 1 ≤ searchBound k S := by
          exact le_trans (by exact Nat.one_le_pow _ _ (by decide)) step.big
        rw [Nat.cast_one,one_pow,one_mul]
        apply le_trans _ (step.fits.trans
          (mul_le_mul_of_nonneg_right h.shrink.1 (Nat.cast_nonneg N)))
        exact le_mul_of_one_le_left (Nat.cast_nonneg S) (one_le_pow₀ (by exact_mod_cast u))
      rw [Nat.cast_zero,zero_mul]
      exact (potential_bounds _ _ _).1
    | succ j ih =>
      obtain ⟨q,S,p,s,logfit,diam,score⟩ := ih (by omega)
      have sz := iter_room unit cp bound big hj logfit
      have lim := log_finish hn s ((pow_le_pow_right₀ unit
        (by omega : j+1 ≤ J+1)).trans bound) logfit
      obtain ⟨i,bad⟩ := fail q S p s lim diam
      obtain ⟨M,step⟩ := root_step h s sz
      obtain ⟨l,lp,fit,gain⟩ := potential_gain h F s step bad
      refine ⟨q*l,M,Nat.mul_pos p lp,step.pos,?_,?_,?_⟩
      · rw [pow_succ D (j+1),mul_assoc]
        exact logfit.trans (mul_le_mul_of_nonneg_left step.divisor
          (pow_nonneg (by linarith) _))
      · rw [Nat.cast_mul,mul_pow,mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (fit.trans (mul_le_of_le_one_left (Nat.cast_nonneg S) h.shrink.2))
          (by positivity : 0 ≤ (q:ℝ)^k)).trans diam
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add score le_rfl).trans gain
  obtain ⟨q,S,_,_,_,_,g⟩ := run J le_rfl
  exact h.stop.not_ge (g.trans (potential_bounds F q S).2)
#print axioms baseFlat
end Folk
