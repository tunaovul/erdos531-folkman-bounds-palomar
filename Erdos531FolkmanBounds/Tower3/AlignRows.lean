module

public import Erdos531FolkmanBounds.Tower3.AlignCramer

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align.Rec

variable {ι : Type} [Fintype ι] {R U N a : ℕ}
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι ℤ} {L : ℕ}

def Near (L N a : ℕ) (x : Tor) := ((L:ℝ)^4*N)^a * ‖x‖ ≤ 1

theorem Near.weak {x : Tor} (h : Near L N a x) (hl : 1 ≤ L) :
    (N:ℝ)^a*‖x‖ ≤ L := by
  apply le_trans _ (h.trans (by exact_mod_cast hl))
  have e : (N:ℝ) ≤ (L:ℝ)^4*N := by
    exact_mod_cast Nat.le_mul_of_pos_left N (pow_pos hl 4)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e _) (norm_nonneg _)

theorem near_scale {M d : ℕ} {x : Tor} (ha : 0 < a) (hl : 1 ≤ L) (hm : 0 < M)
    (hn : L^8*M ≤ N) (hd : d ≤ L^2) (h : (N:ℝ)^a*‖x‖ ≤ L) :
    Near L M a (d^a • x) := by
  have lp : (0:ℝ) < L := by positivity
  have ner : (L:ℝ)*(L^4*M*d)^a ≤ (N:ℝ)^a := by
    have step : L*(L^4*M*d) ≤ N := by
      calc
        _ ≤ L*(L^4*M*L^2) := by gcongr
        _ = L^7*M := by ring
        _ ≤ L^8*M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl (by decide))
        _ ≤ _ := hn
    exact_mod_cast (Nat.mul_le_mul_right ((L^4*M*d)^a) (Nat.le_self_pow ha.ne' L)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left step a : L^a*(L^4*M*d)^a ≤ N^a)
  unfold Near
  apply (mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity)).trans
  rw [Nat.cast_pow,← mul_assoc,← mul_pow]
  apply le_of_mul_le_mul_left _ lp
  rw [← mul_assoc,mul_one]
  exact (mul_le_mul_of_nonneg_right ner (norm_nonneg _)).trans h

theorem near_phase {p d n : ℕ} {x : Tor} (hl : 100 ≤ L) (hp : p ≤ L)
    (ha : 0 < a) (hd : 0 < d) (dl : d ≤ L) (hn : n ≤ N)
    (h : ((L:ℝ)^4*N)^a * ‖d • x‖ ≤ p*(L:ℝ)) :
    0 ≤ (phase (n^a • (d^a • x))).re := by
  have lp : (0:ℝ) < L := by positivity
  have factor : 100*p*L*(n*d)^a ≤ (L^4*N)^a := by
    have e : 100*p*L ≤ L^3 := by
      rw [show L^3 = L*L*L by ring]; gcongr
    apply (Nat.mul_le_mul_right _ (e.trans (Nat.le_self_pow ha.ne' _))).trans
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ L^3*(N*L) := by gcongr
      _ = L^4*N := by ring
  have dd : d^a = d^(a-1)*d := by rw [← pow_succ,Nat.sub_add_cancel ha]
  have le : n^a*d^(a-1) ≤ (n*d)^a := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by omega))
  rw [dd,mul_smul,← mul_smul]
  apply good_phase
  apply norm_nsmul_le.trans
  rw [le_div_iff₀' (by norm_num)]
  have e : (100:ℝ)*p*L*↑(n^a*d^(a-1):ℕ) ≤ ((L:ℝ)^4*N)^a := by
    exact_mod_cast (Nat.mul_le_mul_left (100*p*L) le).trans factor
  by_cases pp : p = 0
  · subst p
    have neg : (0:ℝ) < ((L:ℝ)^4*N)^a ∨ n = 0 := by
      by_cases b : N = 0
      · exact Or.inr (by omega)
      exact Or.inl (by positivity)
    rcases neg with u|u
    · simp only [Nat.cast_zero,zero_mul] at h
      have t := nonpos_of_mul_nonpos_right h u
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) t)).trans zero_le_one
    simp [u,zero_pow ha.ne']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)*L)
  rw [mul_one]
  apply le_trans _ ((mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans h)
  exact le_of_eq (by ring)

theorem new_index (hl : 100 ≤ L) (dim : Fintype.card ι ≤ R) (rl : R ≤ L)
    (bound : R^(6*Fintype.card ι) ≤ L) (hr : 0 < R)
    (hn : 0 < N) (ha : 0 < a) (A : Matrix ι ι ℤ) (small : Small A R) (nd : A.det ≠ 0)
    (T : Finset ι) (θ : ι → Tor) (old : ∀ i ∈ T, Near L N a (lin (A i) θ))
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ R^5)
    (neg : (esum (segment N) (wave (A.det.natAbs^a • θ) a b)).re < 0) :
    ∃ i ∉ T, (A.updateRow i b).det ≠ 0 := by
  by_contra! bad
  have dp := Int.natAbs_pos.mpr nd
  have dl := (small.bound dim hr).trans bound
  have c := cramer_bound small dim hr bound b hb θ (((L:ℝ)^4*N)^a) (by positivity)
    (fun i h => old i (by by_contra e; exact h (bad i e)))
  apply neg.not_ge
  rw [esum,Complex.re_sum]
  apply sum_nonneg
  intro x hx
  obtain ⟨lo,hi⟩ := mem_Ico.mp hx
  have e := near_phase hl (dim.trans rl) ha dp dl (show (x+1).toNat ≤ N by omega) c
  rw [← natCast_zsmul _ ((x+1).toNat^a),Nat.cast_pow,Int.toNat_of_nonneg (by omega)] at e
  rw [wave,lin_scale]
  exact e

#print axioms Near.weak
#print axioms near_scale
#print axioms near_phase
#print axioms new_index
end Folk.Align.Rec
