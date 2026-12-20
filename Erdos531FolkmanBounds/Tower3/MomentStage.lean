module

public import Erdos531FolkmanBounds.Tower3.MomentCosts

/-! Integer length transfer as in StageSize, with the new stage costs. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k m K L : ℕ}

structure Lower (k m L K : ℕ) : Prop where
  long : 2 ≤ K
  inverse : 2^fee k ≤ noiseLen k K
  keep : L ≤ K^stageCost k m
  restart : ∀ T : ℕ, 0 < T → noiseLen k K ≤ T^fee k → L ≤ T^stageCost k m

structure Stage (k m L : ℕ) : Prop where
  big : 2*k^2 ≤ L
  input : 2^(countCost k m ^ 2) ≤ short k L
  lower : ∀ K, short k L ≤ K^countCost k m → Lower k m L K

theorem lower_size (hk : 2 ≤ k)
    (large : 2^(stageCost k m ^ 2) ≤ L) (sq : L ≤ short k L ^ 2)
    (u : short k L ≤ K ^ countCost k m) : Lower k m L K := by
  have b := fee_pos hk
  have e := b.trans_le (count_min hk m)
  have a := Zpos k
  have x := fee_margin hk
  have y := stage_min hk m
  have up := sq.trans (Nat.pow_le_pow_left u 2)
  rw [← pow_mul] at up
  have d : 2^(fee k * 2) ≤ K := by
    apply power_transfer (by positivity : 0 < countCost k m * 2) _ up
    apply le_trans _ large
    apply Nat.pow_le_pow_right (by decide)
    rw [show fee k * 2 * (countCost k m * 2) = 4*fee k*countCost k m by ring]
    exact y.trans (Nat.le_self_pow (by decide) _)
  have lng : 2 ≤ K := (Nat.le_self_pow (by positivity) _).trans d
  have p : K ≤ noiseLen k K ^ 2 := by
    apply floor_sq a
    have z : 2*Z₀ k ≤ fee k := by omega
    have v := Nat.pow_le_pow_left z 2
    apply le_trans _ (cost_sq d)
    linarith only [v]
  have r : countCost k m * 2 ≤ stageCost k m :=
    le_trans (by nlinarith [Nat.mul_le_mul_right (countCost k m) b] : countCost k m * 2 ≤ 4*fee k*countCost k m) y
  refine ⟨lng,power_transfer (by decide : 0 < 2) d p,
    up.trans (Nat.pow_le_pow_right (by omega) r),?_⟩
  intro T tp h
  have v := up.trans (Nat.pow_le_pow_left (p.trans (Nat.pow_le_pow_left h 2)) _)
  rw [← pow_mul,← pow_mul] at v
  apply v.trans
  apply Nat.pow_le_pow_right tp
  rw [show fee k*(2*(countCost k m*2)) = 4*fee k*countCost k m by ring]
  exact y

theorem stage_size (hk : 2 ≤ k)
    (large : 2^(stageCost k m ^ 2) ≤ L) : Stage k m L := by
  have a := Zpos k
  have x := fee_margin hk
  have y := stage_min hk m
  have b := fee_pos hk
  have e := b.trans_le (count_min hk m)
  have u : 2*countCost k m ≤ stageCost k m :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 4*fee k)) y
  have v : 8*Z₀ k ≤ stageCost k m := by have := count_min hk m; omega
  have p : 2 ≤ stageCost k m := by omega
  have lo : stageCost k m ^ 2 ≤ L := by
    apply cost_sq
    apply le_trans _ large
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have sq : L ≤ short k L ^ 2 := by
    apply floor_sq (by positivity : 0 < 4*Z₀ k)
    apply le_trans _ lo
    linarith only [Nat.pow_le_pow_left v 2]
  refine ⟨(k_margin hk).trans (?_ : fee k ≤ L),?_,fun K => lower_size hk large sq⟩
  · have := count_min hk m
    exact le_trans (by omega : fee k ≤ stageCost k m)
      ((Nat.le_self_pow (by decide) _).trans lo)
  · apply power_transfer (by decide : 0 < 2) _ sq
    apply le_trans _ large
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.pow_le_pow_left u 2]


#print axioms lower_size
#print axioms stage_size
end Folk.Moment
