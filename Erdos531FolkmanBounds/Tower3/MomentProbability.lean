module

public import Erdos531FolkmanBounds.Tower3.MomentIncrement

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


def denom (k m : ℕ) : ℕ := 2^(7*k*2^m)
def chance (k m : ℕ) : ℝ := 1/denom k m

variable {k m : ℕ}

theorem denom_pos (k m : ℕ) : 0 < denom k m := by unfold denom; positivity
theorem chance_pos (k m : ℕ) : 0 < chance k m := by
  unfold chance; have := denom_pos k m; positivity

theorem chance_step (k m : ℕ) : chance k (m+1) = chance k m ^ 2 := by
  rw [chance,chance,one_div_pow,← Nat.cast_pow,denom,denom,← pow_mul,pow_succ 2 m,
    ← mul_assoc (7*k)]

theorem chance_half (hk : 2 ≤ k) : chance k 1 ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact_mod_cast (Nat.le_self_pow (by positivity : 7*k*2^1 ≠ 0) 2)

theorem chance_mean (hk : 2 ≤ k) (m : ℕ) : 4*chance k m ≤ (γ k)^(2^m) := by
  have bound : 4*(10*k^4) ≤ 2^(7*k) := by
    rw [← mul_assoc]
    apply (Nat.mul_le_mul (by decide : 4*10 ≤ 2^6)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 4)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a : 4*(10*k^4)^(2^m) ≤ denom k m := by
    apply (Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity : 2^m ≠ 0) 4)).trans
    rw [← mul_pow,denom,pow_mul]
    exact Nat.pow_le_pow_left bound _
  have p := denom_pos k m
  rw [chance,γ,← one_div,one_div_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast a

theorem denom_small (hk : 2 ≤ k) (mk : m ≤ k) : 8*denom k m ≤ rare k := by
  unfold denom rare
  rw [show 8 = 2^3 by decide,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have e : 10*k*2^m ≤ 2^(4*k) := by
    apply (Nat.mul_le_mul_right _ (ten_k hk)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t : 3 ≤ 3*k*2^m := (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  linarith only [e,t]

theorem chance_large (hk : 2 ≤ k) (mk : m ≤ k) :
    8*(1/(rare k:ℝ)) ≤ chance k m := by
  have d := denom_pos k m
  have r : 0 < rare k := by unfold rare; positivity
  rw [chance,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast denom_small hk mk

theorem eta_rare (hk : 2 ≤ k) : 4*k*eta k ≤ 1/(rare k:ℝ) := by
  have b := cost_combine (x := 2^(4*k)) (y := 4*k) hk
    ((by omega : 4*k ≤ 10*k).trans ((ten_k hk).trans (Nat.pow_le_pow_right (by decide) (by omega))))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have p := Zpos k
  have r : 0 < rare k := by unfold rare; positivity
  rw [eta,Align.tol,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast b.le

theorem eta_bump (hk : 2 ≤ k) : 4*eta k ≤ bump k := by
  have b : 4*2^(20*k) < Z₀ k := cost_combine (x := 20*k) hk
    ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))) (by
      have u := Nat.mul_le_mul_left 2 (ten_k hk)
      have v := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*k+1 ≤ 17*k)
      rw [pow_succ] at v; omega)
  have p := Zpos k
  rw [eta,Align.tol,bump,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact_mod_cast b.le

#print axioms denom_pos
#print axioms chance_pos
#print axioms chance_step
#print axioms chance_half
#print axioms chance_mean
#print axioms denom_small
#print axioms chance_large
#print axioms eta_rare
#print axioms eta_bump
end Folk.Moment
