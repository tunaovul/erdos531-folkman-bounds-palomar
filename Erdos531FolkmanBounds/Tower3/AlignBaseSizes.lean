module

public import Erdos531FolkmanBounds.Tower3.AlignCentres

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H d D k s W U q T a : ℕ}

theorem integer_window (hd : 0 < d) (room : 2*d ≤ D) (big : 2^(D^2) ≤ H) :
    ∃ T : ℕ, 2^D ≤ T ∧ T^d ≤ H ∧ H ≤ T^D := by
  have dp : 0 < D := by omega
  have ex : ∃ n : ℕ, H < n^d :=
    ⟨H+1,(Nat.lt_succ_self H).trans_le (Nat.le_self_pow hd.ne' _)⟩
  have t := Nat.find_spec ex
  have b : 2^D < Nat.find ex := by
    by_contra! e
    apply t.not_ge
    apply (Nat.pow_le_pow_left e _).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by rw [sq]; gcongr; omega)).trans big
  let T := Nat.find ex - 1
  have tl : 2^D ≤ T := by unfold T; omega
  have ht : 2 ≤ T := (Nat.le_self_pow dp.ne' _).trans tl
  refine ⟨T,tl,le_of_not_gt (Nat.find_min ex (show T < Nat.find ex by unfold T; omega)),?_⟩
  apply t.le.trans
  have f : Nat.find ex ≤ T^2 := by
    have g : Nat.find ex = T+1 := by unfold T; omega
    rw [g]; nlinarith
  apply (Nat.pow_le_pow_left f d).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) room

theorem base_room (hk : 2 ≤ k) (hu : 100 ≤ U) (ku : k ≤ U) :
    2*((3*(U^8)^k*k+1)*10) ≤ U^(2^(100*k^2)) := by
  have p : 0 < U := by omega
  have ex : 8*k+2 ≤ 2^(100*k^2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  apply le_trans _ (Nat.pow_le_pow_right p ex)
  rw [pow_add,← pow_mul]
  have b : 1 ≤ U^(8*k)*U := Nat.mul_pos (pow_pos p _) p
  have g := Nat.mul_le_mul_left (U^(8*k)) ku
  have h := Nat.mul_le_mul_left (U^(8*k)*U) hu
  rw [sq U,← mul_assoc (U^(8*k)) U U]
  nlinarith

theorem base_upper (hq : q ≤ (T^3)^((U^8)^k))
    (fit : T^((3*(U^8)^k*k+1)*10) ≤ H) : (q^k*T)^10 ≤ H := by
  apply le_trans _ fit
  rw [pow_mul T _ 10,pow_succ T,pow_mul T _ k,pow_mul T 3]
  gcongr

theorem base_near (ht : 3 ≤ T) (hq : 0 < q) (size : (q^k*T)^10 ≤ H)
    (ak : a ≤ k) {b z : Tor} (near : ‖z-b‖ ≤ 2/(H:ℝ)) (ok : ‖q^a • b‖ ≤ 1/↑(T^3:ℕ)) :
    ‖q^a • z‖ ≤ 1/(T:ℝ)^2 := by
  have tp : 0 < T := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) size
  have fit : q^a*T^3 ≤ H := by
    apply le_trans _ size
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (ak.trans
      (Nat.le_mul_of_pos_right _ (by decide)))) (Nat.pow_le_pow_right tp (by decide))
  have bound : ‖q^a • z - q^a • b‖ ≤ 2/(T:ℝ)^3 := by
    rw [← smul_sub]
    apply norm_nsmul_le.trans
    apply (mul_le_mul_of_nonneg_left near (Nat.cast_nonneg _)).trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (2:ℝ),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast fit) (by norm_num)
  apply (norm_le_norm_sub_add _ (q^a • b)).trans
  apply (add_le_add bound ok).trans
  rw [Nat.cast_pow,← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_right (by norm_num; exact_mod_cast ht) (by positivity)

#print axioms integer_window
#print axioms base_room
#print axioms base_upper
#print axioms base_near
end Folk.Align
