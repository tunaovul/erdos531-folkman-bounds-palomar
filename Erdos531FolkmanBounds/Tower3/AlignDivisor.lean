module

public import Erdos531FolkmanBounds.Tower3.AlignAssemble

/-! The smaller calls all use the same size allowance and reciprocal
tolerance, so their divisors can be compared with integer powers alone. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m H B s W : ℕ}

def allowance (x : ℕ) := x^20
def precision (x : ℕ) := x^(10^6 : ℕ)
def inner (k m x : ℕ) := divisor k m (allowance x) (precision x)

structure Scale (k m s W H : ℕ) : Prop where
  hk : 2 ≤ k
  hm : m+1 < k
  hs : 0 < s
  hw : 2^20 ≤ W
  large : 2^(divisor k (m+1) s W ^ 2) ≤ H

namespace Scale
variable (a : Scale k m s W H)
local notation "x" => X k s W
local notation "b" => inner k m (X k s W)

include a
theorem wpos : 0 < W := Nat.lt_of_lt_of_le (by decide) a.hw

theorem prefactor : 2^(100*k^2) ≤ x :=
  Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos a.hs a.wpos) _)

theorem sw : s*W ≤ x := by
  have hs := a.hs
  exact (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (Nat.le_mul_of_pos_left _
    (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (le_refl _)) _))

theorem base : 2^20 ≤ x :=
  a.hw.trans ((Nat.le_mul_of_pos_left W a.hs).trans a.sw)

theorem dim : k ≤ x := by
  have hk := a.hk
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k ≤ 100*k^2 by nlinarith)).trans a.prefactor)

theorem xpos : 0 < x := Nat.lt_of_lt_of_le (by decide) a.base

theorem prec : 2^20 ≤ precision x :=
  a.base.trans (Nat.le_self_pow (by decide) _)

theorem inner_lower : x^10 ≤ b := by
  have hx := a.xpos
  have t : x ≤ allowance x * precision x :=
    (Nat.le_self_pow (by decide : 20 ≠ 0) _).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hx _))
  apply (Nat.pow_le_pow_left t 10).trans
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(100*k^2))).trans
    (Nat.le_self_pow (by positivity) _)

theorem bpos : 0 < b := (pow_pos a.xpos 10).trans_le a.inner_lower

theorem inner_upper : b^8 ≤ divisor k (m+1) s W := by
  have h : X k (allowance x) (precision x) ≤ x^(1+(20+10^6)*10) := by
    unfold X allowance precision
    rw [pow_add _ 1,pow_one, pow_mul _ (20+10^6),pow_add _ 20]
    exact Nat.mul_le_mul_right _ a.prefactor
  unfold inner divisor
  rw [← pow_mul]
  apply (Nat.pow_le_pow_left h _).trans
  rw [← pow_mul, pow_succ (10^12 : ℕ)]
  apply Nat.pow_le_pow_right a.xpos
  rw [← mul_assoc (2^(100*k^2))]
  have t := Nat.mul_le_mul_left (2^(100*k^2)*(10^12)^m)
    (by decide : (1+(20+10^6)*10)*8 ≤ 10^12)
  exact le_trans (le_of_eq (by ac_rfl)) t

theorem budget : 3*(b*(b*b)) ≤ divisor k (m+1) s W := by
  have hb := a.bpos
  have h : 3 ≤ b :=
    (by decide : 3 ≤ 2^20).trans (a.base.trans
      ((Nat.le_self_pow (by decide) _).trans a.inner_lower))
  apply le_trans _ a.inner_upper
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← sq,← pow_succ',← pow_succ']
  exact Nat.pow_le_pow_right hb (by decide)

theorem final_size : (2*(m+1)*precision x)^2 ≤ b := by
  have h1 : 2 ≤ x := (by decide : 2 ≤ 2^20).trans a.base
  have h2 : m+1 ≤ x := a.hm.le.trans a.dim
  have t : 2*(m+1) ≤ allowance x := by
    apply (Nat.mul_le_mul h1 h2).trans
    rw [← sq]
    exact Nat.pow_le_pow_right a.xpos (by decide)
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right (precision x) t) 2).trans
  apply (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos a.xpos 20) (pow_pos a.xpos _))
    (by decide : 2 ≤ 10)).trans
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(100*k^2))).trans
    (Nat.le_self_pow (by positivity) _)

theorem reserve : 2^(b^2) ≤ H := by
  have h := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans a.inner_upper
  exact (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h 2)).trans a.large

theorem big : 0 < H := (pow_pos (by decide : 0 < 2) _).trans_le a.large
end Scale

theorem Grid.pass {c : ℕ} (g : Grid k m H B) (hb : 0 < B) (h : 2^(c*B) ≤ H) :
    2^c ≤ g.T := by
  apply le_of_pow_le_pow_left₀ hb.ne' (Nat.zero_le _)
  rw [← pow_mul]
  exact h.trans g.lower

namespace Scale
variable (a : Scale k m s W H)
local notation "x" => X k s W
local notation "b" => inner k m (X k s W)
include a

theorem first (g : Grid k m H b) : 2^(b^2) ≤ g.T := by
  apply g.pass a.bpos
  apply le_trans _ a.large
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_right a.bpos
    (by decide : 2+1 ≤ 8)).trans (a.inner_upper.trans (Nat.le_self_pow (by decide) _)))

theorem second (p : Pair k m H b) : 2^(b^2) ≤ p.grid.T := by
  apply p.grid.pass (Nat.mul_pos a.bpos a.bpos)
  apply le_trans _ a.large
  rw [← sq,← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_right a.bpos
    (by decide : 2+2 ≤ 8)).trans (a.inner_upper.trans (Nat.le_self_pow (by decide) _)))

theorem last (p : Pair k m H b) (h : Grid k m p.grid.T b) :
    2*(m+1)*precision x ≤ h.T.sqrt := by
  apply Nat.le_sqrt'.mpr
  apply a.final_size.trans
  apply Nat.lt_two_pow_self.le.trans
  exact h.pass a.bpos (by simpa only [sq] using a.second p)

theorem room (p : Pair k m H b) (d : ℤ) :
    (p.atD d).Room k H (divisor k (m+1) s W) b (1 / precision x) :=
  p.grid.room d (le_trans (by decide) a.hk) (pow_pos a.xpos _) a.budget (a.last p)

theorem cost (p : Pair k m H b) :
    2*(p.grid.q : ℝ)*p.grid.T.sqrt.sqrt/H ≤ 1 / (precision x : ℝ) := by
  apply p.grid.provision_cost (le_trans (by decide) a.hk) _ (pow_pos a.xpos _)
  have h : 2*precision x ≤ 2*(m+1)*precision x :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  exact h.trans ((Nat.le_self_pow (by decide) _).trans
    (a.final_size.trans ((Nat.le_self_pow (by decide) _).trans
      (Nat.lt_two_pow_self.le.trans (a.second p)))))

#print axioms wpos
#print axioms prefactor
#print axioms sw
#print axioms base
#print axioms dim
#print axioms xpos
#print axioms prec
#print axioms inner_lower
#print axioms bpos
#print axioms inner_upper
#print axioms budget
#print axioms final_size
#print axioms reserve
#print axioms big
#print axioms Grid.pass
#print axioms first
#print axioms second
#print axioms last
#print axioms room
#print axioms cost
end Scale
end Folk.Align
