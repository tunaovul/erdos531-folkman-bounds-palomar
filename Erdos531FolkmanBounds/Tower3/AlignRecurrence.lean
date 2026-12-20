module

public import Erdos531FolkmanBounds.Tower3.AlignSearch

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align.Rec

variable {ι : Type} [Fintype ι] {R U N a : ℕ}

theorem homogeneous (hu : 100 ≤ U) (ur : U ≤ R) (dim : Fintype.card ι ≤ U)
    (ha : 0 < a) (au : a ≤ U) (exp : 64^a ≤ U) (θ : ι → Tor) :
    ∃ b : ℕ, 0 < b ∧ b ≤ R^(U^5) ∧ ∀ i, ‖b^a • θ i‖ ≤ 1/(R:ℝ) := by
  let L := R^(U^3)
  have up : 0 < U := by omega
  have rp : 0 < R := by omega
  have rl : R ≤ L := Nat.le_self_pow (by positivity) _
  have c : 6*U*U + U ≤ U^3 := by
    have h := Nat.mul_le_mul_right (U^2) hu
    nlinarith
  have bd : R^(6*Fintype.card ι) ≤ L := by
    apply Nat.pow_le_pow_right rp
    exact (Nat.mul_le_mul_left _ dim).trans ((Nat.le_mul_of_pos_right _ up).trans (by omega))
  have cost : (R^(6*U))^(64^a)*a.factorial ≤ L := by
    have t : a.factorial ≤ R^U := (Nat.factorial_le_pow _).trans
      ((Nat.pow_le_pow_left (au.trans ur) _).trans (Nat.pow_le_pow_right rp au))
    apply (Nat.mul_le_mul_left _ t).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right rp ((Nat.add_le_add_right (Nat.mul_le_mul_left _ exp) _).trans c)
  have ident : Small (1 : Matrix ι ι ℤ) R := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact Nat.one_le_pow _ _ rp
    exact Nat.zero_le _
  obtain ⟨b,p,le,h⟩ := search (by omega) up ur dim ha (hu.trans (ur.trans rl)) rl bd cost
    U 1 ident (by simp) ∅ (by simpa) θ (by simp)
  refine ⟨b,p,le.trans ?_,h⟩
  unfold length L
  rw [← pow_succ',← pow_mul]
  apply Nat.pow_le_pow_right rp
  rw [show U^5 = U^3*U^2 by ring]
  apply Nat.mul_le_mul_left
  nlinarith

theorem bill {E : ℕ} (hu : 100 ≤ U) (he : 1 ≤ E) :
    (1+U*E)*U^5 + E ≤ U^8*E := by
  have h : E ≤ U^6*E := Nat.le_mul_of_pos_left _ (by positivity)
  have g : 1 ≤ U*E := Nat.mul_pos (by omega) he
  calc
    _ ≤ (U*E+U*E)*U^5 + U^6*E := by gcongr
    _ = 3*U^6*E := by ring
    _ ≤ U^2*U^6*E := by gcongr; nlinarith
    _ = _ := by ring

theorem mixed (hu : 100 ≤ U) (ur : U ≤ R) (dim : Fintype.card ι ≤ U)
    (j : ℕ) (ju : j ≤ U) (exp : 64^j ≤ U) (θ : ι → Tor) (w : ι → ℕ)
    (pos : ∀ i, 0 < w i) (deg : ∀ i, w i ≤ j) :
    ∃ b : ℕ, 0 < b ∧ b ≤ R^((U^8)^j) ∧ ∀ i, ‖b^(w i) • θ i‖ ≤ 1/(R:ℝ) := by
  induction j generalizing θ w with
  | zero =>
    refine ⟨1,by decide,Nat.one_le_pow _ _ (by omega),fun i => ?_⟩
    exact ((pos i).not_ge (deg i)).elim
  | succ j ih =>
    let E := (U^8)^j
    let P := 1+U*E
    have ep : 0 < E := by unfold E; positivity
    have rp : 0 < R := by omega
    have pr : R ≤ R^P := Nat.le_self_pow (by unfold P; omega) _
    obtain ⟨b,bp,bl,hb⟩ := homogeneous hu (ur.trans pr) dim (Nat.succ_pos j) ju exp θ
    by_cases zj : j = 0
    · subst j
      refine ⟨b,bp,bl.trans ?_,fun i => ?_⟩
      · rw [← pow_mul,pow_succ' (U^8) 0]
        exact Nat.pow_le_pow_right rp ((Nat.le_add_right _ E).trans (bill hu ep))
      rw [show w i = 0+1 by have := pos i; have := deg i; omega]
      exact (hb i).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast pr))
    obtain ⟨c,cp,cl,hc⟩ := ih (by omega) ((Nat.pow_le_pow_right (by decide : 0 < 64)
      (Nat.le_succ _)).trans exp) (fun i => b^(w i) • θ i) (fun i => min (w i) j)
      (fun i => lt_min (pos i) (by omega)) (fun _ => min_le_right _ _)
    refine ⟨b*c,Nat.mul_pos bp cp,(Nat.mul_le_mul bl cl).trans ?_,fun i => ?_⟩
    · rw [← pow_mul,← pow_add,pow_succ' (U^8)]
      exact Nat.pow_le_pow_right rp (bill hu ep)
    rw [mul_comm,mul_pow,mul_smul]
    by_cases lo : w i ≤ j
    · simpa only [min_eq_left lo] using hc i
    rw [show w i = j+1 by have := deg i; omega]
    apply norm_nsmul_le.trans
    apply (mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)).trans
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have e : c^(j+1)*R ≤ R^P := by
      calc
        _ ≤ (R^E)^U*R := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left cl _).trans
          (Nat.pow_le_pow_right (pow_pos rp E) ju))
        _ = R^P := by unfold P; rw [← pow_mul,← pow_succ,mul_comm E,add_comm]
    exact_mod_cast e

#print axioms homogeneous
#print axioms bill
#print axioms mixed
end Folk.Align.Rec
