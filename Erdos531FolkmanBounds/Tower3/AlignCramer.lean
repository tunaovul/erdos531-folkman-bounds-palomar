module

public import Erdos531FolkmanBounds.Tower3.AlignDetector
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align.Rec

variable {ι : Type} [Fintype ι] {R U N a : ℕ}
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι ℤ} {L : ℕ}

def Small (A : Matrix ι ι ℤ) (R : ℕ) := ∀ i j, (A i j).natAbs ≤ R^5

theorem Small.update (h : Small A R) {b : ι → ℤ} (hb : ∀ i, (b i).natAbs ≤ R^5)
    (i : ι) : Small (A.updateRow i b) R := by
  intro j l
  by_cases e : j = i
  · subst j; rw [updateRow_self]; exact hb _
  rw [updateRow_ne e]
  exact h _ _

theorem Small.bound (h : Small A R) (size : Fintype.card ι ≤ R) (hr : 0 < R) :
    A.det.natAbs ≤ R^(6*Fintype.card ι) := by
  let p := Fintype.card ι
  have one (σ : Equiv.Perm ι) :
      |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i| ≤ ↑((R^5)^p : ℕ) := by
    rw [abs_mul,show |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e],one_mul,
      Finset.abs_prod,Nat.cast_pow]
    convert! prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset ι)) => abs_nonneg (A (σ i) i))
      (g := fun _ => ((R^5:ℕ):ℤ)) (fun i _ => by
        rw [← Int.natCast_natAbs]; exact_mod_cast h (σ i) i) using 1
    rw [prod_const,card_univ]
  have d : |A.det| ≤ ↑(p.factorial*(R^5)^p:ℕ) := by
    rw [Matrix.det_apply']
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun σ _ => one σ)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Nat.cast_mul]
  rw [← Int.natCast_natAbs] at d
  have fac : p.factorial ≤ R^p :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left size _)
  apply (show A.det.natAbs ≤ p.factorial*(R^5)^p by exact_mod_cast d).trans
  rw [show 6*Fintype.card ι = p + 5*p by unfold p; omega,pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ fac

theorem cramer_lin (A : Matrix ι ι ℤ) (b : ι → ℤ) (θ : ι → Tor) :
    A.det • lin b θ = ∑ i, (A.updateRow i b).det • lin (A i) θ := by
  have eq (j : ι) : A.det * b j = ∑ i, (A.updateRow i b).det * A i j := by
    have e := congrFun (Matrix.mulVec_cramer A.transpose b) j
    simp only [mulVec,dotProduct,transpose_apply,cramer_transpose_apply,det_transpose,
      Pi.smul_apply,smul_eq_mul] at e
    exact e.symm.trans (sum_congr rfl fun i _ => mul_comm _ _)
  unfold lin
  simp only [smul_sum,← mul_smul,eq,sum_smul]
  rw [sum_comm]

theorem abs_smul (z : ℤ) (x : Tor) : ‖z.natAbs • x‖ = ‖z • x‖ := by
  rw [← natCast_zsmul x,Int.natCast_natAbs]
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_smul,norm_neg]

theorem cramer_bound (small : Small A R) (size : Fintype.card ι ≤ R)
    (hr : 0 < R) (bound : R^(6*Fintype.card ι) ≤ L)
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ R^5) (θ : ι → Tor) (C : ℝ) (hc : 0 ≤ C)
    (close : ∀ i, (A.updateRow i b).det ≠ 0 → C * ‖lin (A i) θ‖ ≤ 1) :
    C * ‖A.det.natAbs • lin b θ‖ ≤ Fintype.card ι * (L:ℝ) := by
  rw [abs_smul,cramer_lin]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc).trans
  rw [mul_sum]
  apply le_trans _ (show ∑ _i : ι, (L:ℝ) = Fintype.card ι * (L:ℝ) by simp).le
  apply sum_le_sum
  intro i _
  by_cases e : (A.updateRow i b).det = 0
  · simp [e]
  rw [← abs_smul]
  apply (mul_le_mul_of_nonneg_left norm_nsmul_le hc).trans
  rw [mul_left_comm]
  apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (close i e)).trans
  exact_mod_cast ((small.update hb i).bound size hr).trans bound

#print axioms Small.update
#print axioms Small.bound
#print axioms cramer_lin
#print axioms abs_smul
#print axioms cramer_bound
end Folk.Align.Rec
