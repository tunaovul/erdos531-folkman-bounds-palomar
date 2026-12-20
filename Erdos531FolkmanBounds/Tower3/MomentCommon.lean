module

public import Erdos531FolkmanBounds.Tower3.MomentSlot

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


variable {m T R p q M : ℕ}

theorem fraction (hm : 0 < M) (hp : 0 < p) (rt : R^2 ≤ T)
    (fit : (p*M)^10 ≤ T) (hr : 0 < R) :
    (p:ℝ)*M ≤ Align.tol R * T := by
  have e : (p*M)^2 ≤ T :=
    (Nat.pow_le_pow_right (Nat.mul_pos hp hm) (by decide : 2 ≤ 10)).trans fit
  have b : R*(p*M) ≤ T := by
    rcases le_total R (p*M) with u|u
    · exact (Nat.mul_le_mul_right _ u).trans (by rw [← sq]; exact e)
    exact (Nat.mul_le_mul_left _ u).trans (by rw [← sq]; exact rt)
  rw [Align.tol,div_mul_eq_mul_div,one_mul,le_div_iff₀' (by positivity)]
  exact_mod_cast b

theorem scale_mul (p q : ℕ) (x : Tup m) : scale (p*q) x = scale p (scale q x) :=
  stretch_mul _ _ _ _

namespace Parent
theorem mean_range (P : Parent m) (q : ℕ) (hm : 0 < M) :
    0 ≤ P.mean q M ∧ P.mean q M ≤ 1 := by
  rw [mean,vec_re]
  have e := real_vec (f := fun x => P.f (scale q x)) hm (fun _ => P.real _)
  exact ⟨e.1,e.2.1⟩

theorem common (P : Parent (m+1)) (ht : 0 < T) (hm : 0 < M) (hp : 0 < p)
    (hr : 0 < R) (rt : R^2 ≤ T) (fit : (p*M)^10 ≤ T) (q : ℕ) :
    ((P.reduce q ht).mean p M)^2 ≤ (P.mean (q*p) M)^2 + 4*Align.tol R := by
  have rp : 0 ≤ Align.tol R := by unfold Align.tol; positivity
  have point (x : Tup m) :
      ((P.reduce q ht).f (scale p x)).re ≤
      av M (fun t => (P.f (scale (q*p) (join t x))).re) + 2*Align.tol R := by
    have h := ((P.pd.nonempty (scale (q*p) x)).dilate q).change ht hm rp
      (fraction hm hp rt fit hr)
    simp only [scale_join,av_re,Nat.cast_mul,mul_assoc,scale_mul]
    simp only [scale_mul] at h
    exact h
  have loss := vec_loss hm point
  rw [← vec_swap,← vec_join M (fun y => (P.f (scale (q*p) y)).re)] at loss
  change (P.reduce q ht).mean p M ≤ P.mean (q*p) M + 2*Align.tol R at loss
  obtain ⟨a,b⟩ := (P.reduce q ht).mean_range p hm
  obtain ⟨c,d⟩ := P.mean_range (q*p) hm
  have g := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr loss) (add_nonneg a c)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add b d) rp]

#print axioms fraction
#print axioms scale_mul
#print axioms mean_range
#print axioms common
end Parent
end Folk.Moment
