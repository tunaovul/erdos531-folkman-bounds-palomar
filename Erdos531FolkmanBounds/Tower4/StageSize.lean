module

public import Erdos531FolkmanBounds.Tower4.StageCosts

/-! REPORT7 §7 line 365. Lengths during a counting stage. -/

@[expose] public section

namespace Folk
variable {k m K L : ℕ}

structure LowerSize (k m L K : ℕ) : Prop where
  long : 2 ≤ K
  inverse : 2^bigB k ≤ perturbLen k K
  keep : L ≤ K^baseR k m
  restart : ∀ T : ℕ, 0 < T → perturbLen k K ≤ T^bigB k → L ≤ T^baseR k m

structure StageSize (k m L : ℕ) : Prop where
  big : 2*k^2 ≤ L
  input : 2^(E k m ^ 2) ≤ lowerLen k L
  lower : ∀ K, lowerLen k L ≤ K^E k m → LowerSize k m L K

theorem baseR_pos (hk : 2 ≤ k) (hm : 1 ≤ m) : 0 < baseR k m :=
  Nat.mul_pos ((bigB_pos k).trans_le (E_lower hk hm)) (pow_pos (bigB_pos k) _)

theorem lower_size (hk : 2 ≤ k) (hm : 1 ≤ m)
    (large : 2^(baseR k m ^ 2) ≤ L) (sq : L ≤ lowerLen k L ^ 2)
    (u : lowerLen k L ≤ K ^ E k m) : LowerSize k m L K := by
  have b := bigB_pos k
  have e := b.trans_le (E_lower hk hm)
  have a := invEps_pos hk
  have x := eps_cost hk
  have y := baseR_min hk m
  have up := sq.trans (Nat.pow_le_pow_left u 2)
  rw [← pow_mul] at up
  have d : 2^(bigB k * 2) ≤ K := by
    apply power_transfer (by positivity : 0 < E k m * 2) _ up
    apply le_trans _ large
    apply Nat.pow_le_pow_right (by decide)
    rw [show bigB k * 2 * (E k m * 2) = 4*bigB k*E k m by ring]
    exact y.trans (Nat.le_self_pow (by decide) _)
  have lng : 2 ≤ K := (Nat.le_self_pow (by positivity) _).trans d
  have p : K ≤ perturbLen k K ^ 2 := by
    apply floor_sq a
    have z : 2*invEps k ≤ bigB k := by omega
    have v := Nat.pow_le_pow_left z 2
    apply le_trans _ (cost_sq d)
    linarith only [v]
  have r : E k m * 2 ≤ baseR k m :=
    le_trans (by nlinarith [Nat.mul_le_mul_right (E k m) b] : E k m * 2 ≤ 4*bigB k*E k m) y
  refine ⟨lng,power_transfer (by decide : 0 < 2) d p,
    up.trans (Nat.pow_le_pow_right (by omega) r),?_⟩
  intro T tp h
  have v := up.trans (Nat.pow_le_pow_left (p.trans (Nat.pow_le_pow_left h 2)) _)
  rw [← pow_mul,← pow_mul] at v
  apply v.trans
  apply Nat.pow_le_pow_right tp
  rw [show bigB k*(2*(E k m*2)) = 4*bigB k*E k m by ring]
  exact y

theorem stage_size (hk : 2 ≤ k) (hm : 1 ≤ m)
    (large : 2^(baseR k m ^ 2) ≤ L) : StageSize k m L := by
  have a := invEps_pos hk
  have x := eps_cost hk
  have y := baseR_min hk m
  have b := bigB_pos k
  have e := b.trans_le (E_lower hk hm)
  have u : 2*E k m ≤ baseR k m :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 4*bigB k)) y
  have v : 8*invEps k ≤ baseR k m := by have := E_lower hk hm; omega
  have p : 2 ≤ baseR k m := by omega
  have lo : baseR k m ^ 2 ≤ L := by
    apply cost_sq
    apply le_trans _ large
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have sq : L ≤ lowerLen k L ^ 2 := by
    apply floor_sq (by positivity : 0 < 4*invEps k)
    apply le_trans _ lo
    linarith only [Nat.pow_le_pow_left v 2]
  refine ⟨(k_cost hk).trans (?_ : bigB k ≤ L),?_,fun K => lower_size hk hm large sq⟩
  · have := E_lower hk hm
    exact le_trans (by omega : bigB k ≤ baseR k m)
      ((Nat.le_self_pow (by decide) _).trans lo)
  · apply power_transfer (by decide : 0 < 2) _ sq
    apply le_trans _ large
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.pow_le_pow_left u 2]

#print axioms stage_size
end Folk
