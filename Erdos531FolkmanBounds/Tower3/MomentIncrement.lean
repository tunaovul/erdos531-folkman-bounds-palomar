module

public import Erdos531FolkmanBounds.Tower3.MomentDrift

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k m L a H : ℕ}

theorem cost_term (hk : 2 ≤ k) (mk : m ≤ k) :
    6*k*((2^m+1)*order k) ≤ 2^(17*k) := by
    have u : 2^m+1 ≤ 2^(k+1) := by
      have d := Nat.pow_le_pow_right (by decide : 0 < 2) mk
      have e := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ]; omega
    apply (Nat.mul_le_mul ((by omega : 6*k ≤ 10*k).trans (ten_k hk))
      (Nat.mul_le_mul_right (order k) u)).trans
    unfold order
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_front (hk : 2 ≤ k) (mk : m ≤ k) :
    3^(2*m+12*k)*(10*k) ≤ 2^(31*k) := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (2*m+12*k)) (ten_k hk)
  rw [← pow_mul,← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem cost_exponent (hk : 2 ≤ k) {x : ℕ} (hx : x ≤ 2^(17*k)) :
    31*k+x < 2^(40*k) := by
  have u := Nat.mul_le_mul_left 4 (ten_k hk)
  have z : 4*2^(3*k) ≤ 2^(17*k) := by
    rw [show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2^(17*k+1) < 2^(40*k) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [pow_succ] at e
  omega

theorem cost_combine (hk : 2 ≤ k) {x y : ℕ} (hy : y ≤ 2^(31*k)) (hx : x ≤ 2^(17*k)) :
    y * 2^x < Z₀ k := by
  have e := Nat.pow_lt_pow_right (by decide : 1 < 2) (cost_exponent hk hx)
  rw [pow_add] at e
  exact (Nat.mul_le_mul_right _ hy).trans_lt e

theorem error_int (hk : 2 ≤ k) (mk : m ≤ k) :
    3^(2*m+12*k)*(10*k) * 2^(6*k*((2^m+1)*order k)) < Z₀ k :=
  cost_combine hk (cost_front hk mk) (cost_term hk mk)

theorem error_small (hk : 2 ≤ k) (mk : m ≤ k) :
    loss k (2*m+12*k) < (floorMass k) ^ ((2^m+1)*order k) := by
  have p := Zpos k
  unfold loss eta Align.tol floorMass
  rw [one_div_pow,← pow_mul,← mul_assoc,← mul_div_assoc,mul_one,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast error_int hk mk

theorem excess_gap (hk : 2 ≤ k) (mk : m ≤ k) {α : ℝ} (ha : γ k ≤ α) :
    (α+bump k)^(2^m*order k) + loss k (2*m+12*k) < gain k m α := by
  have p := (floor_pos k).trans_le ((floor_mean hk).trans ha)
  have t := bump_pos k
  have r : 0 < order k := by unfold order; positivity
  apply (add_lt_add_right (error_small hk mk) _).trans_le
  rw [gain,pow_mul,pow_mul (floorMass k)]
  have fp := floor_pos k
  exact (pow_add_pow_le (x := (α+bump k)^(2^m)) (y := (floorMass k)^(2^m+1)) (by positivity) (by positivity) r.ne').trans
    (pow_le_pow_left₀ (by positivity) (drift hk mk ha) _)

theorem increment [NeZero L] {f : ZMod L → ℝ} (hk : 2 ≤ k) (h : Colour f)
    (alpha : γ k ≤ cycMean f) (ha : 0 < a) (width : (a:ℝ)*H ≤ eta k*L)
    (big : 2^(C k ^ 2) ≤ H) (mk : m ≤ k)
    (high : gain k m (cycMean f) ≤ raw f m a H (order k)) :
    ∃ y b T : ℕ, 0 < b ∧ 0 < T ∧ a ∣ b ∧ b*T ≤ a*H ∧ y+b*T ≤ L ∧ H ≤ T^C k ∧
      cycMean f + bump k < density f y b T := by
  have b := base_big hk
  have p : 0 < base k := by omega
  by_contra! fail
  have cap : Cap f a H (base k^(2*m+12*k)) (cycMean f + bump k) := by
    refine ⟨le_add_of_nonneg_right (bump_pos k).le,?_⟩
    intro y d T hd ht div fit inside long
    exact fail y d T hd ht div fit inside (long.trans
      (Nat.pow_le_pow_right ht (Nat.pow_le_pow_right p (by omega : 2*m+12*k ≤ 30*k))))
  have size : 2^(base k^(2*m+12*k+2)) ≤ H := by
    apply le_trans _ big
    rw [C,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right p (by omega))
  exact (excess_gap hk mk alpha).not_ge
    (high.trans (local_bound (p := 12*k) hk h mk rfl ha width size cap))

#print axioms cost_term
#print axioms cost_front
#print axioms cost_exponent
#print axioms cost_combine
#print axioms error_int
#print axioms error_small
#print axioms excess_gap
#print axioms increment
end Folk.Moment
