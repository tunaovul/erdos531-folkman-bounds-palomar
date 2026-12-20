module

public import Erdos531FolkmanBounds.Tower4.Cyclic

/-! REPORT7 §3.3, lines 171–172, carry and endpoints. -/

@[expose] public section

namespace Folk

def DefectOn (γ : ℤ → Tor) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ i j, i ∈ box L → j ∈ box L → i+j ∈ box L → ‖γ i + γ j - γ (i+j)‖ ≤ δ

theorem intervalStability {L : ℕ} (hL : 0 < L) {δ : ℝ} (small : 8*δ < 1)
    (γ : ℤ → Tor) (approx : DefectOn γ L δ) :
    ∃ a : Tor, ∀ h ∈ box L, ‖γ h - h • a‖ ≤ 4*δ := by
  let : NeZero L := ⟨hL.ne'⟩
  have pos : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨u, hu, -⟩ := shortLift (γ L)
  let c : Tor := ↑(u / L)
  have hc : (L : ℤ) • c = γ L := by
    unfold c
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast,
      mul_div_cancel₀ _ pos.ne', hu]
  have zero : ‖γ 0‖ ≤ δ := by
    have z : (0 : ℤ) ∈ box L := by simp [box]
    simpa using approx 0 0 z z (by simpa)
  have nn := (norm_nonneg _).trans zero
  let g (i : ZMod L) := γ i.val - (i.val : ℤ) • c
  have defect (i j : ZMod L) : ‖g i + g j - g (i+j)‖ ≤ 2*δ := by
    have hi := i.val_lt
    have hj := j.val_lt
    have hij := (i+j).val_lt
    unfold g
    by_cases h : i.val + j.val < L
    · have e : ((i+j).val : ℤ) = (i.val : ℤ) + j.val := by
        rw [ZMod.val_add_of_lt h, Nat.cast_add]
      rw [e, add_smul, show γ ↑i.val - (i.val : ℤ) • c + (γ ↑j.val - (j.val : ℤ) • c) -
          (γ ((i.val : ℤ) + j.val) - ((i.val : ℤ) • c + (j.val : ℤ) • c)) =
          γ ↑i.val + γ ↑j.val - γ ((i.val : ℤ) + j.val) by abel]
      exact (approx _ _ (by rw [box, Finset.mem_Icc]; omega)
        (by rw [box, Finset.mem_Icc]; omega) (by rw [box, Finset.mem_Icc]; omega)).trans
        (by linarith)
    have hsum := ZMod.val_add_val_of_le (a := i) (b := j) (by omega)
    let k := (L : ℤ) - j.val
    have ek : ((i+j).val : ℤ) + k = i.val := by unfold k; omega
    have ej : (j.val : ℤ) + k = L := by unfold k; omega
    have mk : k ∈ box L := by rw [box, Finset.mem_Icc]; omega
    have b₁ := approx j.val k (by rw [box, Finset.mem_Icc]; omega)
      mk (by rw [box, Finset.mem_Icc]; omega)
    have b₂ := approx (i+j).val k (by rw [box, Finset.mem_Icc]; omega)
      mk (by rw [box, Finset.mem_Icc]; omega)
    rw [ej, ← hc] at b₁
    rw [ek] at b₂
    have ident : (i.val : ℤ) • c + (j.val : ℤ) • c =
        ((i+j).val : ℤ) • c + (L : ℤ) • c := by
      rw [← add_smul, ← add_smul, show (i.val : ℤ) + j.val = (↑(i+j).val : ℤ) + L by omega]
    have t := (norm_sub_le _ _).trans (add_le_add b₁ b₂)
    rw [two_mul]
    apply le_trans _ t
    apply le_of_eq
    congr 1
    rw [show (i.val : ℤ) • c = ((i+j).val : ℤ) • c + (L : ℤ) • c - (j.val : ℤ) • c
      by rw [← ident]; abel]
    abel
  obtain ⟨f, hf⟩ := cyclicStability g (by linarith) defect
  let a := c + f 1
  have good (i : ℕ) (hi : i ≤ L) : ‖γ ↑i - (i : ℤ) • a‖ ≤ 2*δ := by
    have mul : (i : ℤ) • f 1 = f (i : ZMod L) := by
      rw [← map_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_one]
    unfold a
    rw [smul_add, mul]
    rcases hi.eq_or_lt with h | h
    · rw [h, ZMod.natCast_self, map_zero, add_zero, hc, sub_self, norm_zero]
      linarith
    have t := hf (i : ZMod L)
    unfold g at t
    rw [ZMod.val_natCast_of_lt h, sub_sub] at t
    exact t
  refine ⟨a, fun h mh => ?_⟩
  rw [box, Finset.mem_Icc] at mh
  by_cases hp : 0 ≤ h
  · have t := good h.toNat (by omega)
    rw [Int.toNat_of_nonneg hp] at t
    linarith
  have t := good (-h).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -h), neg_smul] at t
  have d := approx h (-h) (by rw [box, Finset.mem_Icc]; omega)
    (by rw [box, Finset.mem_Icc]; omega) (by simp [box])
  rw [add_neg_cancel] at d
  have b := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add d zero)) t)
  rw [sub_add_cancel, show γ h + γ (-h) - (γ (-h) - -(h • a)) = γ h - h • a by abel] at b
  linarith
#print axioms intervalStability
end Folk
