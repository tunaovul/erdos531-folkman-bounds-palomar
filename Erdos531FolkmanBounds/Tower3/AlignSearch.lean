module

public import Erdos531FolkmanBounds.Tower3.AlignRows

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align.Rec

variable {ι : Type} [Fintype ι] {R U N a : ℕ}
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι ℤ} {L : ℕ}

theorem inverse_row (hn : 0 < N) (ha : 0 < a) (hr : 8 ≤ R) (hu : 0 < U)
    (hl : (R^(6*U))^(64^a)*a.factorial ≤ L) (ln : L ≤ N)
    (θ : ι → Tor) (b : ι → ℤ)
    (neg : (R:ℝ)^(6*U)*(esum (segment N) (wave θ a b)).re ≤ -(N:ℝ)) :
    (esum (segment N) (wave θ a b)).re < 0 ∧
    ∃ u : ℕ, 0 < u ∧ u ≤ L ∧ (N:ℝ)^a*‖u • lin b θ‖ ≤ L := by
  let B := R^(6*U)
  let z := esum (segment N) (wave θ a b)
  have bp : 8 ≤ B := hr.trans (Nat.le_self_pow (by positivity) R)
  have t : B^(64^a) ≤ L := (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans hl
  have h : (B:ℝ)*z.re ≤ -(N:ℝ) := by unfold B z; rw [Nat.cast_pow]; exact neg
  constructor
  · by_contra! e
    have u : 0 ≤ (B:ℝ)*z.re := mul_nonneg (by positivity) e
    linarith [show (0:ℝ) < N by positivity]
  have large : (N:ℝ) ≤ B*‖z‖ := by
    have e := mul_le_mul_of_nonneg_left (abs_le.mp (Complex.abs_re_le_norm z)).1
      (Nat.cast_nonneg (α := ℝ) B)
    linarith
  obtain ⟨l,lp,lb,g⟩ := weyl_power ha hn bp (t.trans ln) ((monomial a (lin b θ)).shift 1)
    (l := 0) (u := N) (fun _ h => h) large
  refine ⟨l*a.factorial,Nat.mul_pos lp (Nat.factorial_pos _),
    (Nat.mul_le_mul_right _ lb).trans hl,?_⟩
  rw [mul_smul,← Nat.cast_pow]
  exact g.trans (by exact_mod_cast t)

def length (L j : ℕ) := L^(8*(j+1))

theorem length_step (L j : ℕ) : length L (j+1) = L^8 * length L j := by
  unfold length
  rw [← pow_add]
  congr 1
  omega

theorem search (hr : 8 ≤ R) (hu : 0 < U) (ur : U ≤ R) (dim : Fintype.card ι ≤ U)
    (ha : 0 < a) (hl : 100 ≤ L) (rl : R ≤ L) (bound : R^(6*Fintype.card ι) ≤ L)
    (cost : (R^(6*U))^(64^a)*a.factorial ≤ L)
    (j : ℕ) (A : Matrix ι ι ℤ) (small : Small A R) (nd : A.det ≠ 0)
    (T : Finset ι) (count : Fintype.card ι ≤ T.card + j)
    (θ : ι → Tor) (old : ∀ i ∈ T, Near L (length L j) a (lin (A i) θ)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ L * length L j ∧ ∀ i, ‖b^a • θ i‖ ≤ 1/(R:ℝ) := by
  induction j using Nat.strong_induction_on generalizing A T θ with
  | h j ih =>
    let N := length L j
    let d := A.det.natAbs
    have lp : 0 < L := by omega
    have ln : L ≤ N := Nat.le_self_pow (by omega : 8*(j+1) ≠ 0) L
    have np := lp.trans_le ln
    have dp : 0 < d := Int.natAbs_pos.mpr nd
    have dl : d ≤ L := (small.bound (dim.trans ur) (by omega)).trans bound
    by_cases yes : ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∀ i, ‖n^a • (d^a • θ) i‖ ≤ 1/(R:ℝ)
    · obtain ⟨n,npos,nle,ok⟩ := yes
      refine ⟨d*n,Nat.mul_pos dp npos,Nat.mul_le_mul dl nle,fun i => ?_⟩
      rw [mul_comm,mul_pow,mul_smul]
      exact ok i
    push Not at yes
    obtain ⟨b,hb,neg⟩ := detect hr hu ur dim np _ yes
    obtain ⟨neg',u,up,ul,g⟩ := inverse_row np ha hr hu cost ln _ b neg
    obtain ⟨i,hi,det⟩ := new_index hl (dim.trans ur) rl bound (by omega) np ha
      A small nd T θ old b hb neg'
    have card := card_le_univ (insert i T)
    rw [card_insert_of_notMem hi] at card
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have step : L^8 * length L j ≤ N := (length_step L j).ge
    have mp : 0 < length L j := pow_pos lp _
    have ud : u*d ≤ L^2 := (Nat.mul_le_mul ul dl).trans_eq (sq L).symm
    have upd (r) (m : r ∈ insert i T) :
        Near L (length L j) a (lin ((A.updateRow i b) r) ((u*d)^a • θ)) := by
      by_cases e : r = i
      · subst r
        rw [updateRow_self,mul_pow,mul_smul,lin_scale]
        have e : u^a = u^(a-1)*u := by rw [← pow_succ,Nat.sub_add_cancel ha]
        rw [e,mul_smul]
        -- remove the single u supplied by the inverse estimate
        apply (mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity)).trans
        rw [← mul_assoc]
        have le : ((L:ℝ)^4*length L j)^a * ↑(u^(a-1):ℕ) ≤
            ((L:ℝ)^4*length L j)^a * ↑(u^a:ℕ) := by
          gcongr; omega
        apply (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans
        rw [Nat.cast_pow,← mul_pow]
        have hh : L*(L^4*length L j*u)^a ≤ N^a := by
          apply (Nat.mul_le_mul_right _ (Nat.le_self_pow ha.ne' L)).trans
          rw [← mul_pow]
          apply Nat.pow_le_pow_left
          apply le_trans _ step
          calc
            _ ≤ L*(L^4*length L j*L) := by gcongr
            _ = L^6*length L j := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp (by decide))
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < L)
        rw [← mul_assoc,mul_one]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (norm_nonneg _)).trans g
      rw [updateRow_ne e,lin_scale]
      exact near_scale ha lp mp step ud ((old r ((mem_insert.mp m).resolve_left e)).weak lp)
    obtain ⟨v,vp,vl,ok⟩ := ih j (by omega) _ (small.update hb i) det (insert i T)
      (by rw [card_insert_of_notMem hi]; omega) _ upd
    refine ⟨v*(u*d),by positivity,?_,fun r => ?_⟩
    · apply (Nat.mul_le_mul vl (ud.trans (Nat.pow_le_pow_right lp (by decide : 2 ≤ 8)))).trans
      rw [length_step]; exact le_of_eq (by ring)
    rw [mul_pow,mul_smul]
    exact ok r

#print axioms inverse_row
#print axioms length_step
#print axioms search
end Folk.Align.Rec
