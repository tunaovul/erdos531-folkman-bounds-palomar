module

public import Erdos531FolkmanBounds.Tower4.MaxTranslate

/-! REPORT7 §7 lines 334–346. Both colours are frequent on the
homogeneous translate. Peak density decreases little on a refinement. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k n d L : ℕ} {χ : ℕ → Bool} {c : Bool} {P Q : Prog}

theorem Prog.avg_shift_diff (P : Prog) (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) {z : ℕ}
    {ε : ℝ} (div : P.step ∣ z) (small : (z:ℝ) ≤ ε * P.vol) :
    P.avgOn f ≤ P.avgOn (fun x => f (x+z)) + 2*ε := by
  linarith [(abs_le.mp (P.translate f hf div small)).1]

theorem peak_loss (h : Peak n χ c Q) (div : P.step ∣ Q.step)
    {ε : ℝ} (fit : (Q.vol:ℝ) ≤ ε * P.vol) :
    P.avgOn (colourInd n χ c) ≤ Q.avgOn (colourInd n χ c) + 2*ε := by
  let f := colourInd n χ c
  have b (j) (m : j ∈ range Q.len) : P.avgOn f ≤
      P.avgOn (fun x => f (x + Q.step*j)) + 2*ε :=
    P.avg_shift_diff f (colour_abs _ _ _) (dvd_mul_of_dvd_left div _)
      ((by exact_mod_cast Nat.mul_le_mul_left Q.step (mem_range.mp m).le :
        (↑(Q.step*j:ℕ):ℝ) ≤ Q.vol).trans fit)
  have t := le_avg Q.nonempty b
  rw [avg_add,avg_const Q.nonempty] at t
  apply t.trans
  apply add_le_add _ le_rfl
  unfold Prog.avgOn
  rw [avg_swap]
  apply avg_le P.nonempty
  intro i _
  exact h.best ⟨P.atIndex i,Q.step,Q.len,P.positive i,Q.hd,Q.hl⟩ rfl rfl

theorem both_colours (_hk : 2 ≤ k) (miss : ¬ FS k n χ) (c : Bool)
    (hd : 0 < d) (fit : d*k^2 ≤ n) :
    ∃ j ∈ Icc 1 (k^2), χ (d*j) = c := by
  by_contra! h
  let a (i : Fin k) := d*(i.val+1)
  have inj : Function.Injective a := fun _ _ e =>
    Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd e))
  have p (i : Fin k) : 0 < a i := by unfold a; positivity
  have b : ∑ i : Fin k, (i.val+1) ≤ k^2 := by
    apply (sum_le_sum (s := univ) (fun i _ => (show i.val+1 ≤ k from i.isLt))).trans
    simp [sq]
  have bound : ∑ i, a i ≤ n := by
    unfold a
    rw [← mul_sum]
    exact (Nat.mul_le_mul_left d b).trans fit
  refine miss ⟨a,inj,p,bound,!c,?_⟩
  intro T m
  have q : ∑ i ∈ T, (i.val+1) ∈ Icc 1 (k^2) :=
    mem_Icc.mpr ⟨sum_pos (fun _ _ => Nat.succ_pos _) m,
      (sum_le_sum_of_subset (subset_univ T)).trans b⟩
  unfold a
  rw [← mul_sum]
  have v := h _ q
  cases c <;> simp_all only [Bool.not_false,Bool.not_true,Bool.not_eq_true,Bool.not_eq_false]

theorem homogeneous_many (hk : 2 ≤ k) (miss : ¬ FS k n χ) (c : Bool)
    (hd : 0 < d) (fit : d*L ≤ n) :
    (↑(L/k^2:ℕ):ℝ) ≤ (k:ℝ)^2 * ∑ j ∈ Icc 1 L, colourInd n χ c (d*j) := by
  let A := k^2
  let g j := colourInd n χ c (d*j)
  have p (j) : 0 ≤ g j := (colour_bounds _ _ _ _).1
  have one (i) (mi : i ∈ Icc 1 (L/A)) : (1:ℝ) ≤ ∑ j ∈ Icc 1 A, g (i*j) := by
    obtain ⟨hi,u⟩ := mem_Icc.mp mi
    have t := (Nat.le_div_iff_mul_le (show 0 < A by unfold A; positivity)).mp u
    have q : d*i*A ≤ n := by rw [mul_assoc]; exact (Nat.mul_le_mul_left _ t).trans fit
    obtain ⟨j,mj,e⟩ := both_colours hk miss c (Nat.mul_pos hd hi) q
    apply le_trans _ (single_le_sum (f := fun j => g (i*j)) (fun j _ => p _) mj)
    have hj := mem_Icc.mp mj
    have z : d*(i*j) ≤ n := by
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_left _ hj.2).trans q
    rw [mul_assoc] at e
    exact le_of_eq (ite_eq_left (show d*(i*j) ∈ Icc 1 n ∧ χ (d*(i*j)) = c from
      ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.mul_pos hi hj.1),z⟩,e⟩)).symm
  have row (j) (mj : j ∈ Icc 1 A) : ∑ i ∈ Icc 1 (L/A), g (i*j) ≤ ∑ y ∈ Icc 1 L, g y := by
    obtain ⟨hj,v⟩ := mem_Icc.mp mj
    have inj : Function.Injective (fun i => i*j) := fun _ _ e => Nat.eq_of_mul_eq_mul_right hj e
    rw [← sum_image inj.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => p y)
    intro y m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨pi,w⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.mul_pos pi hj,(Nat.mul_le_mul_right _ w).trans
      ((Nat.mul_le_mul_left _ v).trans (Nat.div_mul_le_self _ _))⟩
  have a := sum_le_sum one
  rw [sum_comm (s := Icc 1 (L/A)) (t := Icc 1 A)] at a
  simpa [A,g] using a.trans (sum_le_sum row)

def γ (k : ℕ) := (10*(k:ℝ)^4)⁻¹
theorem peak_lower (hk : 2 ≤ k) (miss : ¬ FS k n χ) (h : Peak n χ c P)
    (large : 2*k^2 ≤ P.len) (fit : P.vol ≤ n) : γ k ≤ P.avgOn (colourInd n χ c) := by
  let Q : Prog := ⟨P.step,P.step,P.len,P.hd,P.hd,P.hl⟩
  apply le_trans _ (h.best Q rfl rfl)
  have e : Q.avgOn (colourInd n χ c) =
      (∑ j ∈ Icc 1 P.len, colourInd n χ c (P.step*j)) / P.len := by
    have t : Icc 1 P.len = (range P.len).image (fun i => i+1) := by
      ext j
      simp only [mem_Icc,mem_image,mem_range]
      exact ⟨fun _ => ⟨j-1,by omega,by omega⟩,by rintro ⟨i,h,rfl⟩; omega⟩
    rw [t,sum_image (show Function.Injective (fun i : ℕ => i+1) from
      fun _ _ h => Nat.add_right_cancel h).injOn]
    simp [Prog.avgOn,avg,Q,Prog.atIndex,mul_add,add_comm]
  have m := homogeneous_many (L := P.len) hk miss c P.hd fit
  have p := P.hl
  have a : P.len ≤ 2*k^2*(P.len/k^2) := by
    have v := Nat.mod_add_div P.len (k^2)
    have z := Nat.mod_lt P.len (show 0 < k^2 by positivity)
    nlinarith
  have b : (P.len:ℝ) ≤ 2*k^2*↑(P.len/k^2:ℕ) := by exact_mod_cast a
  rw [e,γ,inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (k:ℝ)^2),Nat.cast_nonneg (α := ℝ) P.len]

#print axioms peak_lower
#print axioms peak_loss
end Folk
