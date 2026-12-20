module

public import Erdos531FolkmanBounds.Tower3.AlignCoverage

/-! Numerical allowances for the graph-to-alignment implication. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m H s W : ℕ}

def spread (x : ℕ) := x^40000

namespace Scale
variable (a : Scale k m s W H)
local notation "x" => X k s W
local notation "b" => inner k m (X k s W)

include a

theorem spread_pos : 0 < spread x := pow_pos a.xpos _

theorem spread_small : 5*spread x^2 < precision x := by
  have h : 5 < x := (by decide : 5 < 2^20).trans_le a.base
  apply (Nat.mul_lt_mul_of_pos_right h (pow_pos a.spread_pos 2)).trans_le
  unfold spread precision
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right a.xpos (by decide)

theorem prec_le : precision x ≤ b := by
  apply le_trans _ a.final_size
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow (by decide) _)

theorem wide (g : Grid k m H b) : 2*spread x ≤ g.T := by
  have h : 2*spread x ≤ 5*spread x^2 :=
    Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)
  exact h.trans (a.spread_small.le.trans (a.prec_le.trans
    ((Nat.le_self_pow (by decide) _).trans (Nat.lt_two_pow_self.le.trans (a.first g)))))

theorem first_long (g : Grid k m H b) : 200 ≤ g.T :=
  (by decide : 200 ≤ 2^20).trans (a.prec.trans (a.prec_le.trans
    ((Nat.le_self_pow (by decide) _).trans (Nat.lt_two_pow_self.le.trans (a.first g)))))

theorem second_long (p : Pair k m H b) : 16 ≤ p.h.T :=
  (by decide : 16 ≤ 2^20).trans (a.prec.trans (a.prec_le.trans
    ((Nat.le_self_pow (by decide) _).trans (Nat.lt_two_pow_self.le.trans (a.second p)))))

theorem unseen {n : ℕ} (size : n ≤ x^4) :
    (n : ℝ)*tol (count x) ≤ tol W/2 := by
  have hw := a.wpos
  have hc : 0 < count x := pow_pos a.xpos _
  have h : n * (W*2) ≤ count x := by
    apply (Nat.mul_le_mul size (Nat.mul_le_mul a.w_le
      ((by decide : 2 ≤ 2^20).trans a.base))).trans
    rw [← sq,← pow_add]
    exact Nat.pow_le_pow_right a.xpos (by decide)
  unfold tol
  rw [mul_one_div,← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

theorem cover_budget :
    s * (1000000*(W:ℝ)^2 * tol x) ≤ tol W/2 := by
  have hk := a.hk
  have hw := a.wpos
  have hx := a.xpos
  have hs := a.hs
  have c : 2000000 ≤ 2^(100*k^2) :=
    (by decide : 2000000 ≤ 2^21).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have h : 2000000*(s*W^3) ≤ x := by
    apply Nat.mul_le_mul c
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_right hw (by decide))
  unfold tol
  rw [mul_one_div,← mul_div_assoc,← div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have r : 2000000*(s*(W:ℝ)^3) ≤ x := by exact_mod_cast h
  linarith only [r]

#print axioms spread_pos
#print axioms spread_small
#print axioms prec_le
#print axioms wide
#print axioms first_long
#print axioms second_long
#print axioms unseen
#print axioms cover_budget
end Scale
end Folk.Align
