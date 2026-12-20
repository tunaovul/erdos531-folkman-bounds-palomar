module

public import Erdos531FolkmanBounds.Tower3.MomentIteration

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


/- The three integer parameters in (15). Z is the reciprocal error. -/
def radius (k Z : ℕ) := 1000*k*Z
def budget (k Z : ℕ) := divisor k k 1 ((radius k Z)^4)
def B (k Z : ℕ) := budget k Z ^ (10*k)
def Z₀ (k : ℕ) := 2^(2^(40*k))

variable {k m Z H : ℕ}

theorem radius_big (hk : 2 ≤ k) (hz : 0 < Z) : 1000 ≤ radius k Z :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans (Nat.le_mul_of_pos_right _ hz)

theorem budget_big (hk : 2 ≤ k) (hz : 0 < Z) : radius k Z ^ 2 ≤ budget k Z := by
  have p : 0 < radius k Z := lt_of_lt_of_le (by decide) (radius_big hk hz)
  unfold budget divisor X
  rw [one_mul]
  apply (Nat.pow_le_pow_right p (by decide : 2 ≤ 4)).trans
  apply (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(100*k^2))).trans
    (Nat.le_self_pow (by positivity) _)

theorem B_big (hk : 2 ≤ k) (hz : 0 < Z) : Z ≤ B k Z := by
  have t : Z ≤ radius k Z := Nat.le_mul_of_pos_left _ (by positivity)
  exact t.trans ((Nat.le_self_pow (by decide) _).trans
    ((budget_big hk hz).trans (Nat.le_self_pow (by positivity) _)))

theorem raw_error (hk : 2 ≤ k) (hz : 0 < Z) (mk : m ≤ k) :
    (m:ℝ)*(22*Align.tol (radius k Z)) ≤ Align.tol Z := by
  have a : m*22*Z ≤ radius k Z := by
    apply Nat.mul_le_mul_right
    rw [mul_comm m]
    exact Nat.mul_le_mul (by decide) mk
  have r := radius_big hk hz
  have rp : 0 < radius k Z := by omega
  rw [Align.tol,Align.tol,← mul_assoc,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast a

theorem contraction (hk : 2 ≤ k) (hz : 0 < Z) (mk : m ≤ k)
    (large : 2^(B k Z ^ 2) ≤ H) (P : Parent m) :
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧ (q:ℝ)*M ≤ Align.tol Z * H ∧ H ≤ M^(B k Z) ∧
      P.sqMean H ≤ (P.mean q M)^2 + Align.tol Z := by
  let R := radius k Z
  let D := budget k Z
  have r : 1000 ≤ R := radius_big hk hz
  have rd : R^2 ≤ D := budget_big hk hz
  have d : 20 ≤ D := by nlinarith
  have dp : 0 < D := by omega
  have w : 2^20 ≤ R^4 := (by decide : 2^20 ≤ 1000^4).trans (Nat.pow_le_pow_left r _)
  have hw : 5*R^2 < R^4 := by
    rw [show R^4 = R^2*R^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have size : 2^(D^(m+2)) ≤ H := by
    apply le_trans _ large
    unfold B
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right dp (by omega))
  obtain ⟨q,M,hq,hm,fit,lb,h⟩ := Parent.iterate hk (by omega : 2 ≤ R) hw w d rd le_rfl mk size P
  have z : Z^2 ≤ H := (Nat.pow_le_pow_left
    (show Z ≤ R from Nat.le_mul_of_pos_left _ (by positivity)) _).trans
      (rd.trans (long_enough dp size))
  exact ⟨q,M,hq,hm,fraction hm hq z fit hz,lb.trans (Nat.pow_le_pow_right hm
    (Nat.pow_le_pow_right dp (by omega : m+1 ≤ 10*k))),
    h.trans (add_le_add le_rfl (raw_error hk hz mk))⟩

#print axioms radius_big
#print axioms budget_big
#print axioms B_big
#print axioms raw_error
#print axioms contraction
end Folk.Moment
