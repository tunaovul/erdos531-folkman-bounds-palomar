module

public import Erdos531FolkmanBounds.Tower4.Rare

/-! REPORT7 §4 lines 209–212. A short difference of hits gives a small
step. One large hit then refines the bound, since there is no carry. -/

@[expose] public section

open Finset
namespace Folk

theorem close_hits {m X : ℕ} {S : Finset ℤ} (sub : S ⊆ box m)
    (bound : X ≤ m) (many : 4*m+1 < S.card * X) :
    ∃ x ∈ S, ∃ y ∈ S, y < x ∧ x-y ≤ X := by
  by_contra! bad
  let f (p : ℤ × ℤ) := p.1+p.2
  have maps : Set.MapsTo f (↑(S ×ˢ segment X)) (↑(box (2*m))) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    have h := sub a
    simp only [segment,box,mem_Ico,mem_Icc,Finset.mem_coe,f] at b h ⊢
    omega
  have inj : Set.InjOn f (↑(S ×ˢ segment X)) := by
    intro p hp q hq e
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    simp only [segment,mem_Ico,f] at b d e
    have t := bad _ a _ c
    have u := bad _ c _ a
    exact Prod.ext (by omega) (by omega)
  have h := card_le_card_of_injOn f maps inj
  rw [card_product,segment_card,box_card] at h
  omega

theorem large_hit {S : Finset ℤ} (many : 4 ≤ S.card) : ∃ x ∈ S, (S.card:ℝ) ≤ 4*|(x:ℝ)| := by
  by_contra! bad
  have sub : S ⊆ box (S.card/4) := by
    intro i hi
    have b : 4*|(i:ℝ)| < S.card := bad i hi
    have c : 4*|i| < (S.card:ℤ) := by exact_mod_cast b
    rw [box,mem_Icc]
    rcases le_total 0 i with h|h
    · rw [abs_of_nonneg h] at c; omega
    rw [abs_of_nonpos h] at c; omega
  have k := card_le_card sub
  rw [box_card] at k
  omega

theorem no_wrap (x : ℤ) (a : Tor) (h : |(x:ℝ)| * ‖a‖ ≤ 1/2) :
    ‖x • a‖ = |(x:ℝ)| * ‖a‖ := by
  obtain ⟨t,e,ht⟩ := shortLift a
  have b : |(x:ℝ)*t| = |(x:ℝ)| * ‖a‖ := by rw [abs_mul,ht]
  rw [← b,← e,← AddCircle.coe_zsmul,zsmul_eq_mul]
  exact (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by rw [abs_one,b];exact h)

theorem spacing {m : ℕ} {r δ : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (big : r⁻¹^130 ≤ m) (tiny : m*δ ≤ 1/4) (b : Tor)
    (S : Finset ℤ) (sub : S ⊆ box m) (good : ∀ n ∈ S, ‖n • b‖ ≤ δ)
    (size : r^120 * m < S.card) :
    ∃ l : ℕ, 1 ≤ l ∧ (l:ℝ) ≤ r⁻¹^130 ∧ m*‖l • b‖ ≤ 4*r⁻¹^250*δ := by
  have p : (0:ℝ) < m := lt_of_lt_of_le (by positivity) big
  have m1 : (1:ℝ) ≤ m := by
    have mp : 0 < m := by exact_mod_cast p
    exact_mod_cast (show 1 ≤ m from mp)
  have u := (inv_gap hr sm (show 120 < 130 by decide)).trans big
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at u
  have h : (4:ℝ) ≤ S.card := by linarith
  obtain ⟨n,mn,large⟩ := large_hit (by exact_mod_cast h : 4 ≤ S.card)
  have dn : 0 ≤ δ := (norm_nonneg _).trans (good n mn)
  let X := ⌊r⁻¹^130⌋₊
  have sx : (X:ℝ) ≤ r⁻¹^130 := Nat.floor_le (by positivity)
  have bigX : 10*r⁻¹^120 ≤ X := by
    have g := inv_gap hr sm (show 0 < 120 by decide)
    rw [pow_zero] at g
    have v : r⁻¹^130 < (X:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [inv_gap hr sm (show 120 < 130 by decide)]
  have many : 4*m+1 < S.card*X := by
    have t := mul_le_mul size.le bigX (by positivity) (Nat.cast_nonneg _)
    rw [show r^120*m*(10*r⁻¹^120) = 10*m by rw [inv_pow]; field_simp] at t
    have k : 4*(m:ℝ)+1 < S.card*(X:ℝ) := by linarith
    exact_mod_cast k
  obtain ⟨x,mx,y,my,lt,le⟩ := close_hits sub (by exact_mod_cast sx.trans big) many
  let l := (x-y).toNat
  have e : (l:ℤ) = x-y := by unfold l; omega
  have ub : (l:ℝ) ≤ r⁻¹^130 := le_trans (by exact_mod_cast (show l ≤ X by omega)) sx
  refine ⟨l,by omega,ub,?_⟩
  have small : ‖l • b‖ ≤ 2*δ := by
    rw [← natCast_zsmul b l,e,sub_smul]
    linarith [norm_sub_le (x • b) (y • b),good x mx,good y my]
  have boxn : |(n:ℝ)| ≤ m := by
    have z := sub mn
    rw [box,mem_Icc] at z
    rw [abs_le]; exact_mod_cast z
  have nowrap : |(n:ℝ)| * ‖l • b‖ ≤ 1/2 := by
    linarith [mul_le_mul boxn small (norm_nonneg _) (Nat.cast_nonneg _)]
  have f : |(n:ℝ)| * ‖l • b‖ ≤ r⁻¹^130*δ := by
    rw [← no_wrap n _ nowrap,smul_comm]
    exact norm_nsmul_le.trans (mul_le_mul ub (good n mn) (norm_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos hr 120)
  have id : r^120*(4*r⁻¹^250*δ) = 4*(r⁻¹^130*δ) := by
    rw [show r⁻¹^250 = r⁻¹^120*r⁻¹^130 by rw [← pow_add],inv_pow]
    field_simp
  rw [id]
  linarith [mul_le_mul_of_nonneg_right (size.le.trans large) (norm_nonneg (l • b))]
#print axioms spacing
end Folk
