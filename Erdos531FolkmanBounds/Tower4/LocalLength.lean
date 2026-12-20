module

public import Erdos531FolkmanBounds.Tower4.LocalPowers

/-! REPORT7 §6 lines 315–319. Reserve one fixed integer exponent per
recursive call, with two extra powers for each call's threshold. -/

@[expose] public section

noncomputable section
open Real
namespace Folk
variable {k n i j H Z P M X : ℕ}

theorem localCost_pos (k : ℕ) : 0 < localCost k := by unfold localCost; positivity

theorem localCost_total (hk : 2 ≤ k) : localCost k ^ (k+2) ≤ bigB k := by
  have h : k+2 ≤ 2^(k+1) := Nat.lt_two_pow_self
  unfold localCost bigB localExp
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a : k+1 ≤ 2^(60*k) :=
    (by omega : k+1 ≤ 60*k).trans Nat.lt_two_pow_self.le
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 60*k+1 ≤ 200*k)
  rw [pow_succ] at b
  omega

theorem cost_cap (hk : 2 ≤ k) (nk : n+1 ≤ k) :
    cost k n 1 (localTol k) ≤ (localCost k:ℝ) := by
  have e : (2:ℝ)^(100*k^2)*(↑(1:ℕ):ℝ)/localTol k = (localX k:ℝ) := by
    unfold localX localTol u
    push_cast
    rw [mul_one,div_eq_mul_inv,← inv_pow,inv_div,div_inv_eq_mul]
  rw [cost,e,localCost,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast (2:ℝ) (localExp k)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact_mod_cast localExp_bound hk nk

theorem cost_ready (hk : 2 ≤ k) (nk : n+1 ≤ k)
    (size : 2^(localCost k ^ (n+1+2)) ≤ H) (p : H ≤ P) :
    cost k n 1 (localTol k) ^ 2 ≤ logb 2 P := by
  have t := (show 0 < 2^(localCost k ^ (n+1+2)) by positivity).trans_le (size.trans p)
  have a : 0 ≤ cost k n 1 (localTol k) := by unfold cost; positivity
  apply (pow_le_pow_left₀ a (cost_cap hk nk) 2).trans
  rw [← Nat.cast_pow,le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity),
    Real.rpow_natCast]
  have b := Nat.pow_le_pow_right (localCost_pos k) (by omega : 2 ≤ n+1+2)
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) b).trans (size.trans p)

theorem child_length (hk : 2 ≤ k) (nk : n+1 ≤ k) (p : H ≤ P) (m : M ≤ Z) (hm : 1 ≤ M)
    (fit : (P:ℝ) ≤ (M:ℝ)^cost k n 1 (localTol k)) :
    H ≤ Z^localCost k := by
  have a := fit.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hm : (1:ℝ) ≤ M) (cost_cap hk nk))
  rw [Real.rpow_natCast] at a
  exact (p.trans (by exact_mod_cast a : P ≤ M^localCost k)).trans (Nat.pow_le_pow_left m _)

structure Room (k X i j H : ℕ) : Prop where
  top : X ≤ H^(localCost k ^ i)
  size : 2^(localCost k ^ (j+2)) ≤ H

theorem Room.start (hk : 2 ≤ k) (h : 2^bigB k ≤ X) : Room k X 0 k X :=
  ⟨by simp,(Nat.pow_le_pow_right (by decide) (localCost_total hk)).trans h⟩

theorem Room.step (a : Room k X i (j+1) H) (h : H ≤ Z^localCost k) :
    Room k X (i+1) j Z := by
  have p := localCost_pos k
  constructor
  · apply (a.top.trans (Nat.pow_le_pow_left h _)).trans_eq
    rw [← pow_mul,pow_succ' (localCost k) i]
  have b := a.size.trans h
  rw [show j+1+2=j+2+1 by omega,pow_succ (localCost k),pow_mul 2] at b
  exact le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _) b

theorem Room.pos (a : Room k X i j H) : 0 < H :=
  lt_of_lt_of_le (by positivity) a.size

theorem Room.long (a : Room k X i j H) (hk : 2 ≤ k) (hi : i ≤ k) :
    X ≤ H^bigB k :=
  a.top.trans (Nat.pow_le_pow_right a.pos ((Nat.pow_le_pow_right (localCost_pos k)
    (by omega : i ≤ k+2)).trans (localCost_total hk)))
#print axioms Room.step
#print axioms cost_cap
end Folk
