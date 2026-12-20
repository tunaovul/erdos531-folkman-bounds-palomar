module

public import Erdos531FolkmanBounds.Tower4.Masks

/-! REPORT7 §7 (11). Use the contrapositive with the exact integer
reciprocal of the initial uniformity threshold. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {s k h : ℕ} {I : Subsets s} {f : ℕ → ℝ}
theorem masked_power {P : ℕ} [NeZero P] (sk : s ≤ k) (a : I.Nonempty)
    (G : Subsets s → ℕ → ℝ) (b : ∀ J ∈ univ.erase I, ∀ z, |G J z| ≤ 1) :
    (avg univ (masked P h I f G))^(2^k) ≤ U k P f := by
  rw [U_eq]
  apply subset_cs sk I a _ _ id (fun _ m => (mem_erase.mp m).1) (mask P h G)
  intro J m z
  unfold mask
  split
  · simp
  exact b _ m _

theorem norm_ratio (hk : 2 ≤ k) (sk : s ≤ k) (a : I.Nonempty) (hh : 0 < h) :
    ((↑(8*k*spanLen I h:ℕ):ℝ)/h)^s ≤ normCost k := by
  have e := (span_range a h).2.trans (Nat.mul_le_mul_right h sk)
  have b : (↑(8*k*spanLen I h:ℕ):ℝ)/h ≤ ↑(8*k^2:ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left (8*k) e).trans_eq (by ring)
  unfold normCost
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) b _).trans
    (pow_le_pow_right₀ (by exact_mod_cast (by nlinarith : 1 ≤ 8*k^2)) sk)

theorem power_small (hk : 2 ≤ k) {x : ℝ} (u0 : x^(2^k) < u k 0) :
    |x| ≤ (smallInv k:ℝ)⁻¹ := by
  have even : Even (2^k) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^k ≠ 0) (by positivity)
  rw [even.pow_abs,inv_pow,← Nat.cast_pow,smallInv_pow]
  exact u0.le

theorem short_cs (hk : 2 ≤ k) (sk : s ≤ k) (a : I.Nonempty) (hh : 0 < h)
    (G : Subsets s → ℕ → ℝ) (b : ∀ J ∈ univ.erase I, ∀ z, |G J z| ≤ 1)
    (supp : ∀ i, i ∉ Icc 1 (spanLen I h) → f i = 0)
    (uniform : U k (8*k*spanLen I h) f < u k 0) :
    |avg (cart (Icc 1 h) s) (forms I f G)| ≤ (normCost k:ℝ) * (smallInv k:ℝ)⁻¹ := by
  let P := 8*k*spanLen I h
  have e := (span_range a h).1
  have large : s*h < P := by
    unfold P
    nlinarith
  have p : NeZero P := ⟨by omega⟩
  have z := power_small hk ((masked_power (P := P) (h := h) sk a G b).trans_lt uniform)
  have eq : avg (cart (Icc 1 h) s) (forms I f G) =
      ((P:ℝ)/h)^s * avg univ (masked P h I f G) := by
    rw [masked_sum a G supp large,avg,cart_card,show (Icc 1 h).card = h by simp,
      Nat.cast_pow,div_pow]
    have pp : 0 < P := by omega
    field_simp
  rw [eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((P:ℝ)/h)^s)]
  exact mul_le_mul (norm_ratio hk sk a hh) z (abs_nonneg _) (by positivity)

#print axioms short_cs
end Folk
