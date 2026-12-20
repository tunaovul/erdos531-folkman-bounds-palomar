module

public import Erdos531FolkmanBounds.Tower4.Rows

/-! Central overlap and a pointwise product estimate for line 148. -/

@[expose] public section

open Finset
namespace Folk

theorem central_overlap {L : ℕ} (hl : 100 ≤ L) {h : ℤ} (mh : h ∈ region L) :
    ∃ S : Finset ℤ, (L:ℝ) ≤ 100*S.card ∧
      ∀ x ∈ S, x ∈ box L ∧ x-h ∈ box L ∧
        1/100 ≤ L*D L x ∧ 1/100 ≤ L*D L (x-h) := by
  have pos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let S := shiftSet (box (L/100)) (h/2)
  have size : L ≤ 100*S.card := by
    rw [show S = (box (L/100)).image (fun j => j+h/2) from rfl,
      card_image_of_injective _ (fun _ _ he => add_right_cancel he),box_card]
    omega
  have trim (x : ℤ) (lo : -99*(L:ℤ) ≤ 100*x) (hi : 100*x ≤ 99*(L:ℤ)) :
      x ∈ box L ∧ 1/100 ≤ L*D L x := by
    have m : x ∈ box L := by rw [box,mem_Icc]; omega
    have b : 100*|(x:ℝ)| ≤ 99*L := by
      have g : |100*x| ≤ 99*(L:ℤ) := abs_le.mpr (by constructor <;> omega)
      have g' : |100*(x:ℝ)| ≤ 99*L := by exact_mod_cast g
      rwa [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100)] at g'
    refine ⟨m,?_⟩
    rw [D_inside m,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left b pos.le]
  refine ⟨S,by exact_mod_cast size,?_⟩
  intro x hx
  obtain ⟨j,mj,rfl⟩ := mem_image.mp hx
  simp only [region,box,mem_Icc] at mj mh
  obtain ⟨m,a⟩ := trim (j+h/2) (by omega) (by omega)
  obtain ⟨n,b⟩ := trim (j+h/2-h) (by omega) (by omega)
  exact ⟨m,n,a,b⟩

theorem product_lower {p q s t c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (hs : c ≤ s) (ht : c ≤ t) :
    c^2 ≤ p*q + (|p-s| + |q-t|) := by
  have x : c-p ≤ |p-s| := by linarith [(le_abs_self (s-p)),abs_sub_comm p s]
  have y : c-q ≤ |q-t| := by linarith [(le_abs_self (t-q)),abs_sub_comm q t]
  by_cases h : c ≤ p
  · linarith [mul_le_mul_of_nonneg_left y hc,mul_le_mul_of_nonneg_right h hq,
      mul_le_of_le_one_left (abs_nonneg (q-t)) hc',abs_nonneg (p-s)]
  have m := le_of_not_ge h
  linarith [mul_le_mul_of_nonneg_left x hc,mul_le_mul_of_nonneg_left y hp,
    mul_le_of_le_one_left (abs_nonneg (p-s)) hc',
    mul_le_of_le_one_left (abs_nonneg (q-t)) (m.trans hc')]

theorem overlap_cost {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30) :
    r^6 + 2*r^150 ≤ (r^2/200)^2/100 := by
  have h : 100000000*r ≤ 1 := by linarith
  have u := pow_le_pow_of_le_one hr.le (show r ≤ 1 by linarith) (show 6 ≤ 150 by decide)
  have t : 100000000*r^6 ≤ r^4 := by
    have t' : 100000000*r^2 ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right t' (pow_nonneg hr.le 4)]
  linarith [pow_pos hr 4]
#print axioms central_overlap
end Folk
