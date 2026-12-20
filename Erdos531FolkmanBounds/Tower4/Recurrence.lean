module

public import Erdos531FolkmanBounds.Tower4.Detect

/-! REPORT7 §5.1 lines 235–241. Recurrence with the stated exponent. -/

@[expose] public section

open Finset
namespace Folk

theorem rec_budget {k w : ℕ} (hk : 2 ≤ k) (hw : w ≤ k) :
    (7*16^w+4+w*w)*(w+1) ≤ 2^(20*k^2) := by
  have sq : w*w ≤ 16^w := by
    have g := (Nat.lt_two_pow_self (n := w)).le
    apply (Nat.mul_le_mul g g).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have u : 1 ≤ 16^w := Nat.one_le_pow _ _ (by decide)
  have v : w+1 ≤ 2^w := Nat.lt_two_pow_self
  calc
    _ ≤ 16*16^w * 2^w := Nat.mul_le_mul (by omega) v
    _ = 2^(4+4*w+w) := by rw [pow_add,pow_add, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem rec_denoms {R w : ℕ} {y : ℝ} (hy : 2 ≤ y) (hr : ↑R ≤ y^2) :
    (((8*R^2)^(16^w) : ℕ) : ℝ) * ((R:ℝ)^2*w.factorial) ≤ y^(7*16^w+4+w*w) := by
  have p : 0 < y := by linarith
  have b : 8*(R:ℝ)^2 ≤ y^7 := by
    have m : (8:ℝ) ≤ y^3 := by
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) hy 3)
      norm_num
    have h := mul_le_mul m (pow_le_pow_left₀ (Nat.cast_nonneg R) hr 2)
      (by positivity) (by positivity)
    exact h.trans_eq (by rw [← pow_mul,← pow_add])
  have f : (w.factorial:ℝ) ≤ y^(w*w) := by
    have c : w ≤ 2^w := Nat.le_of_lt Nat.lt_two_pow_self
    have g : (w:ℝ) ≤ y^w := (show (w:ℝ) ≤ 2^w by exact_mod_cast c).trans
      (pow_le_pow_left₀ (by norm_num) hy w)
    rw [pow_mul]
    exact (show (w.factorial:ℝ) ≤ (w:ℝ)^w by exact_mod_cast Nat.factorial_le_pow w).trans
      (pow_le_pow_left₀ (by positivity) g w)
  push_cast
  rw [pow_add y, pow_add y, pow_mul y 7,mul_assoc]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) b _) _ (by positivity) (by positivity)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg R) hr 2
  rw [← pow_mul] at h
  exact mul_le_mul h f (by positivity) (by positivity)

theorem rec_scale {k w X : ℕ} (hk : 2 ≤ k) (hw : w ≤ k)
    (large : 2^(2^(100*k^2)) ≤ X) :
    let y := (X:ℝ)^(1/2^(20*k^2):ℝ)
    2 ≤ y ∧ (y^(7*16^w+4+w*w))^(w+1) ≤ X := by
  intro y
  let G := 2^(20*k^2)
  have pos : 0 < G := by unfold G; positivity
  have h : y^G = (X:ℝ) := by
    have e : y = (X:ℝ)^((G:ℝ)⁻¹) := by unfold y G; push_cast; rw [one_div]
    rw [e,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) pos.ne']
  have u : 2 ≤ y := by
    apply le_of_pow_le_pow_left₀ pos.ne' (by unfold y; positivity)
    rw [h]
    have t : G ≤ 2^(100*k^2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) t).trans large
  refine ⟨u,?_⟩
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ y) (rec_budget hk hw)).trans_eq h

theorem rec_finish {X w R n D : ℕ} {θ : Tor} {y : ℝ} (hy : 2 ≤ y)
    (hw : 1 ≤ w) (hx : 0 < X) (hr : 1 ≤ R)
    (bound : ((D*(R^2*w.factorial) : ℕ) : ℝ)^(w+1) ≤ X)
    (hn : 0 < n) (nb : n ≤ D*(R^2*w.factorial)) (small : (X:ℝ)*‖n • θ‖ ≤ D)
    (ry : y ≤ R) : n ≤ X ∧ ‖(n^w) • θ‖ ≤ y⁻¹ := by
  let Z := D*(R^2*w.factorial)
  have zn : 0 < Z := lt_of_lt_of_le hn nb
  have db : D ≤ Z := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (Nat.factorial_pos w))
  have rb : R ≤ Z := by
    have dp : 0 < D := Nat.pos_of_ne_zero (fun e => by simp [Z,e] at zn)
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) R).trans
      ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos w)).trans (Nat.le_mul_of_pos_left _ dp))
  have z : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z from zn)
  have xp : (0:ℝ) < X := by exact_mod_cast hx
  have yp : 0 < y := by linarith
  constructor
  · have t : (Z:ℝ) ≤ X :=
      (pow_one (Z:ℝ)).symm.le.trans ((pow_le_pow_right₀ z (by omega : 1 ≤ w+1)).trans bound)
    exact nb.trans (by exact_mod_cast t)
  rw [show n^w = n^(w-1)*n by rw [← pow_succ,Nat.sub_add_cancel hw],mul_smul]
  apply norm_nsmul_le.trans
  push_cast
  rw [← one_div,le_div_iff₀ yp]
  apply le_of_mul_le_mul_left _ xp
  rw [mul_one,show (X:ℝ)*((n:ℝ)^(w-1)*‖n • θ‖*y) =
    (n:ℝ)^(w-1)*((X:ℝ)*‖n • θ‖)*y by ring]
  calc
    _ ≤ (Z:ℝ)^(w-1)*Z*Z := by
      apply mul_le_mul _ (ry.trans (by exact_mod_cast rb)) yp.le (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n)
        (by exact_mod_cast nb : (n:ℝ) ≤ Z) _) (small.trans (by exact_mod_cast db))
        (by positivity) (by positivity)
    _ = (Z:ℝ)^(w+1) := by rw [← pow_succ,← pow_succ,Nat.sub_add_cancel hw]
    _ ≤ _ := bound

theorem recurrence : Recurrence := by
  intro k w X θ hk hw wk large
  let y := (X:ℝ)^(1/2^(20*k^2):ℝ)
  let R := ⌈y⌉₊
  obtain ⟨hy,size⟩ := rec_scale hk wk large
  have yr : y ≤ R := Nat.le_ceil _
  have hr : 1 ≤ R := by
    have h : (1:ℝ) ≤ R := by linarith
    exact_mod_cast h
  have hx : 0 < X := lt_of_lt_of_le (by positivity) large
  have yr' : (R:ℝ) ≤ y^2 := by
    have t : (R:ℝ) < y+1 := Nat.ceil_lt_add_one (by linarith)
    change 2 ≤ y at hy
    nlinarith
  rw [Real.rpow_neg (Nat.cast_nonneg X)]
  by_cases miss : ∀ x ∈ segment X, 1/(R:ℝ) < ‖(x+1)^w • θ‖
  · obtain ⟨n,p,b,g⟩ := detected_multiple hr hx hw θ miss
    have z := rec_denoms (w := w) hy yr'
    have j := pow_le_pow_left₀ (by positivity) z (w+1)
    have bb := j.trans size
    have bound : ((((8*R^2)^(16^w)*(R^2*w.factorial):ℕ):ℝ))^(w+1) ≤ X := by
      simpa only [Nat.cast_mul,Nat.cast_pow] using bb
    obtain ⟨lim,ok⟩ := rec_finish hy hw hx hr bound p b g yr
    exact ⟨n,mem_Icc.mpr ⟨p,lim⟩,ok⟩
  push Not at miss
  obtain ⟨x,m,h⟩ := miss
  rw [segment,mem_Ico] at m
  refine ⟨(x+1).toNat,mem_Icc.mpr (by omega),?_⟩
  have e : ((x+1).toNat:ℤ) = x+1 := by omega
  rw [← natCast_zsmul, Nat.cast_pow,e]
  apply h.trans
  exact one_div_le_one_div_of_le (by linarith : 0 < y) yr |>.trans_eq (one_div _)
#print axioms recurrence
end Folk
