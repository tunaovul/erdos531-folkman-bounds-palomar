module

public import Erdos531FolkmanBounds.Tower3.AlignCube

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align.Rec

variable {ι : Type} [Fintype ι] {R U N a : ℕ}
open scoped ComplexConjugate

theorem ties {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) (B : ℝ)
    (small : 4*((S.image f).card : ℝ) ≤ B) :
    4 * (S.card:ℝ)^2 ≤ B * ∑ x ∈ S, ∑ y ∈ S, if f x = f y then (1:ℝ) else 0 := by
  let T := S.image f
  let m (z : β) := ((S.filter (fun x => f x = z)).card:ℝ)
  have maps (x) (h : x ∈ S) : f x ∈ T := mem_image_of_mem f h
  have e : (S.card:ℝ) = ∑ z ∈ T, m z := by
    unfold m
    exact_mod_cast card_eq_sum_card_fiberwise maps
  have u (x) : (∑ y ∈ S, if f x = f y then (1:ℝ) else 0) = m (f x) := by
    simp [m,eq_comm]
  have v : (∑ x ∈ S, m (f x)) = ∑ z ∈ T, m z ^ 2 := by
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl
    intro z _
    rw [sum_congr rfl (fun x hx => congrArg m (mem_filter.mp hx).2),
      sum_const,nsmul_eq_mul,sq]
  simp only [u,v,e]
  apply (mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq ..) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right small (sum_nonneg fun _ _ => sq_nonneg _)

def wave (θ : ι → Tor) (a : ℕ) (b : ι → ℤ) (x : ℤ) : Tor :=
  (x+1)^a • lin b θ

theorem waves (θ : ι → Tor) (a U R : ℕ) (x : ℤ) :
    let S := cube ι U R
    let v := (x+1).toNat^a • θ
    0 ≤ x → (∑ y ∈ S, ∑ z ∈ S, (phase (wave θ a (project y-project z) x)).re) =
      ‖∑ y ∈ S, phase (lin (project y) v)‖^2 := by
  intro S v hx
  have e (b) : (x+1)^a • lin b θ = lin b v := by
    unfold v
    rw [lin_scale,← natCast_zsmul,Nat.cast_pow,Int.toNat_of_nonneg (by positivity)]
  simp only [wave,e]
  simp only [lin_sub,phase_sub,← Complex.re_sum,← mul_sum,← sum_mul,← map_sum]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

theorem detect (hr : 8 ≤ R) (hu : 0 < U) (ur : U ≤ R) (dim : Fintype.card ι ≤ U)
    (hn : 0 < N) (θ : ι → Tor)
    (miss : ∀ n : ℕ, 0 < n → n ≤ N → ∃ i, 1/(R:ℝ) < ‖(n^a) • θ i‖) :
    ∃ b : ι → ℤ, (∀ i, (b i).natAbs ≤ R^5) ∧
      (R:ℝ)^(6*U) * (esum (segment N) (wave θ a b)).re ≤ -(N:ℝ) := by
  let S := cube ι U R
  let B := (R:ℝ)^(6*U)
  have hr' : 0 < R := by omega
  have bp : 0 < B := by unfold B; positivity
  have sp : (0:ℝ) < S.card := by
    unfold S
    rw [cube_card]
    positivity
  have small : 4*((S.image project).card:ℝ) ≤ B := by
    unfold B S
    have t : 4 ≤ R^U := (by omega : 4 ≤ R).trans (Nat.le_self_pow hu.ne' _)
    rw [show 6*U = U+5*U by omega,pow_add]
    exact_mod_cast Nat.mul_le_mul t (image_small hu ur dim)
  have mass := ties S project B small
  let W (y z : ι → Fin U → ℤ) := wave θ a (project y - project z)
  have upper : B * (∑ y ∈ S, ∑ z ∈ S, (esum (segment N) (W y z)).re) ≤ N*(S.card:ℝ)^2 := by
    simp only [esum,Complex.re_sum]
    simp_rw [sum_comm (s := S) (t := segment N)]
    rw [mul_sum]
    apply le_trans _ (show (∑ _x ∈ segment N, (S.card:ℝ)^2) = N*(S.card:ℝ)^2 by
      rw [sum_const,nsmul_eq_mul,segment_card]).le
    apply sum_le_sum
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    obtain ⟨i,h⟩ := miss (x+1).toNat (by omega) (by omega)
    rw [waves θ a U R x lo]
    apply cube_far hr' _ i
    exact h
  by_contra! bad
  have point (y) (hy : y ∈ S) (z) (hz : z ∈ S) :
      B*(N:ℝ)*(if project y = project z then (1:ℝ) else 0) ≤
        B*(esum (segment N) (W y z)).re + N := by
    split
    · next e =>
        have eq : (esum (segment N) (W y z)).re = N := by
          simp [esum,W,wave,e,lin,segment_card]
        rw [eq,mul_one]; exact le_add_of_nonneg_right (by positivity)
    exact (by
      rw [mul_zero]
      exact neg_le_iff_add_nonneg.mp
        (bad (project y - project z) (row_small hu ur hy hz)).le)
  have low := sum_le_sum fun y hy => sum_le_sum (point y hy)
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at low
  have q := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) N)
  have p : 0 < (N:ℝ)*(S.card:ℝ)^2 := by positivity
  linarith only [q,p,low,upper]

#print axioms ties
#print axioms waves
#print axioms detect
end Folk.Align.Rec
