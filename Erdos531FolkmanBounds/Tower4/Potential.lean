module

public import Erdos531FolkmanBounds.Tower4.Single

/-! REPORT7 §5.1. In dimension one the sum of first moments suffices. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
variable {k b J : ℕ} {η r A : ℝ}

def potential (F : Fin b → Input k 1) (q S : ℕ) := ∑ i, (F i).score q S

theorem potential_bounds (F : Fin b → Input k 1) (q S : ℕ) :
    0 ≤ potential F q S ∧ potential F q S ≤ b := by
  refine ⟨sum_nonneg fun i _ => ((F i).score_bounds q S).1,?_⟩
  apply (sum_le_sum (s := univ) fun i _ => ((F i).score_bounds q S).2).trans
  simp

theorem potential_gain (h : Budget k b η r A J) (F : Fin b → Input k 1)
    {q S M : ℕ} (hs : 0 < S) (step : RootStep k S M r) {i : Fin b}
    (hi : η < (F i).var q S) :
    ∃ p : ℕ, 1 ≤ p ∧ (p:ℝ)^k*M ≤ r^1000*S ∧
      potential F q S + r^4 ≤ potential F (q*p) M := by
  obtain ⟨p,hp,fit,g⟩ := (F i).score_gain h hs step hi
  refine ⟨p,hp,fit,?_⟩
  let f j := (F j).score (q*p) M + r^490 - (F j).score q S
  have pos (j : Fin b) (_ : j ∈ (univ : Finset (Fin b))) : 0 ≤ f j :=
    sub_nonneg.mpr ((F j).score_change q h.pos h.small hs step.pos hp fit)
  have z := single_le_sum pos (mem_univ i)
  unfold f at z
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  have cost : (b:ℝ)*r^490 ≤ r^489 := by
    rw [show r^490 = r*r^489 by rw [← pow_succ'],← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg h.pos.le _) h.family
  unfold potential
  linarith [pow_gap h.pos h.small (show 3 < 300 by decide),
    pow_gap h.pos h.small (show 3 < 489 by decide),pow_gap h.pos h.small (show 3 < 4 by decide),
    pow_pos h.pos 3,pow_pos h.pos 490]

theorem Budget.stop (h : Budget k b η r A J) :
    (b:ℝ) < J*r^4 := by
  have bp : (1:ℝ) ≤ b := by exact_mod_cast h.hb
  have kp : (2:ℝ) ≤ k := by exact_mod_cast h.hk
  have u := h.small
  have v : r^(10^7:ℕ) ≤ r^4 :=
    pow_le_pow_of_le_one h.pos.le (by linarith) (by decide)
  apply lt_of_lt_of_le _ (h.rounds.trans (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)))
  have t : 4 ≤ (k:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg b)]

theorem Budget.shrink (h : Budget k b η r A J) : r^1000 ≤ η ∧ r^1000 ≤ 1 := by
  have u := h.small
  have t := pow_le_pow_of_le_one h.pos.le (show r ≤ 1 by linarith) (show 1 ≤ 1000 by decide)
  rw [pow_one] at t
  constructor <;> linarith [h.gap,h.pos]
#print axioms potential_gain
end Folk
