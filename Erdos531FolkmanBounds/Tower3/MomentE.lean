module

public import Erdos531FolkmanBounds.Tower3.MomentThreshold

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k j m L : ℕ} [NeZero L] {f : ZMod L → ℝ}

def failure (k : ℕ) (f : ZMod L → ℝ) (x : Tup m) :=
  flag (W f x < threshold k (cycMean f) m)

def gain (k j : ℕ) (α : ℝ) := (target k j α)^order k

theorem order_even (hk : 2 ≤ k) : Even (order k) := by
  unfold order
  exact Even.pow_of_ne_zero (by decide : Even 2) (by omega)

theorem gain_pos (ha : 0 < cycMean f) (k j : ℕ) : 0 < gain k j (cycMean f) := by
  have s := slack_pos k j
  unfold gain target
  positivity

theorem failure_step (hk : 2 ≤ k) (jk : j+1 ≤ k) (ha : 0 < cycMean f)
    (x : Tup j) (t : ℤ) :
    failure k f (join t x) ≤ failure k f x +
      ((penalty k:ℝ) * gain k (j+1) (cycMean f))⁻¹ *
        (2 * W f x^2 - W f (join t x))^order k := by
  have c := gain_pos ha k (j+1)
  have p : (0:ℝ) < penalty k := by unfold penalty; positivity
  have u := (order_even hk).pow_nonneg (2 * W f x^2 - W f (join t x))
  unfold failure flag
  split
  · next bad =>
      split
      · exact le_add_of_nonneg_right (by positivity)
      next ok =>
        rw [zero_add,← div_eq_inv_mul,one_le_div (by positivity)]
        let b := threshold k (cycMean f) j
        let s := slack k (j+1)
        have sp := slack_pos k (j+1)
        have z : (1+s)*b^2 ≤ 2 * W f x^2 - W f (join t x) := by
          rw [threshold] at bad
          change W f (join t x) < (1-s)*b^2 at bad
          have a := pow_le_pow_left₀ (threshold_nn (show j ≤ k by omega) ha.le)
            (le_of_not_gt ok) 2
          change b^2 ≤ _ at a
          linarith
        apply (mul_le_mul_of_nonneg_right (amplify hk j) c.le).trans
        rw [gain,← mul_pow]
        have pos : 0 < target k (j+1) (cycMean f) := by unfold target; positivity
        exact pow_le_pow_left₀ (by positivity) ((reflected_target jk ha.le).trans z) _
  split <;> positivity

namespace Noise
variable (d : Noise)

def risk (k : ℕ) (f : ZMod L → ℝ) (v : Tup m) :=
  (d.product m).ev fun x => failure k f (v+x)

theorem risk_step (hk : 2 ≤ k) (jk : j+1 ≤ k) (h : Colour f) (ha : 0 < cycMean f)
    (low : d.central f (j+1) (order k) ≤ gain k (j+1) (cycMean f))
    (y : Tup j) (v : ℤ) :
    d.risk k f (join v y) ≤ d.risk k f y + 1/(penalty k:ℝ) := by
  let c := ((penalty k:ℝ)*gain k (j+1) (cycMean f))⁻¹
  have p : (0:ℝ) < penalty k := by unfold penalty; positivity
  have a := gain_pos ha k (j+1)
  have cp : 0 ≤ c := by unfold c; positivity
  have eq (t : ℤ) (x : Tup j) : join v y + join t x = join (v+t) (y+x) := by
    funext i; cases i using Fin.cases <;> simp
  rw [risk,step]
  simp only [eq]
  apply (Law.ev_mono _ (fun x _ => Law.ev_mono _ (fun t _ =>
    failure_step hk jk ha (y+x) (v+t)))).trans
  have e (u : ℝ) : d.μ.ev (fun _ => u) = u := by
    rw [Law.ev,← sum_mul,d.prob,one_mul]
  simp only [Law.ev_add,Law.ev_mul,e]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left ((d.R h (order k) v y).trans low) cp).trans_eq
  unfold c
  field_simp

theorem risk_bound (hk : 2 ≤ k) (mk : m ≤ k) (h : Colour f) (ha : 0 < cycMean f)
    (low : ∀ j, 0 < j → j ≤ m → d.central f j (order k) ≤ gain k j (cycMean f))
    (v : Tup m) : d.risk k f v ≤ m*(1/(penalty k:ℝ)) := by
  induction m with
  | zero =>
    rw [risk,empty]
    simp [failure,flag,W,faceMean,vertices_zero,threshold]
  | succ m ih =>
    let y : Tup m := fun i => v i.succ
    have b := d.risk_step hk mk h ha (low _ (by omega) le_rfl) y (v 0)
    rw [show join (v 0) y = v from join_tail _] at b
    apply b.trans
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega) (fun j p l => low j p (by omega)) y) le_rfl

theorem E (hk : 2 ≤ k) (mk : m ≤ k) (h : Colour f) (ha : 0 < cycMean f)
    (high : ∃ v : Tup m, 1/(rare k:ℝ) ≤ d.risk k f v) :
    ∃ j, 0 < j ∧ j ≤ m ∧ gain k j (cycMean f) ≤ d.central f j (order k) := by
  by_contra! low
  obtain ⟨v,hv⟩ := high
  have b := hv.trans (d.risk_bound hk mk h ha (fun j p l => (low j p l).le) v)
  have pp : 0 < penalty k := by unfold penalty; positivity
  have rp : 0 < rare k := by unfold rare; positivity
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at b
  exact (penalty_large hk).not_ge ((show penalty k ≤ m*rare k by exact_mod_cast b).trans
    (Nat.mul_le_mul_right _ mk))

#print axioms order_even
#print axioms gain_pos
#print axioms failure_step
#print axioms risk_step
#print axioms risk_bound
#print axioms E
end Noise
end Folk.Moment
