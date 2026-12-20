module

public import Erdos531FolkmanBounds.Tower4.ShortBoxes

/-! REPORT7 §6 lines 302–307. The full cyclic box equals U. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {n M P : ℕ} [NeZero P]

theorem avg_range_shift (f : ZMod P → ℝ) (z : ZMod P) :
    avg (range P) (fun j => f (z+j)) = cycMean f := by
  rw [← cyc_shift f z,cyc_range]

theorem box_full_const (f : ZMod P → ℝ) (n : ℕ) (z : ZMod P) :
    boxMean P (n+1) (progressionSeq f 1 z) =
      cycMean (fun a => cycMean (fun b =>
        boxMean P n (fun i => f (a+(i:ZMod P))*f (b+(i:ZMod P))))) := by
  rw [boxMean_succ]
  let g (a b : ZMod P) := boxMean P n (fun i => f (a+(i:ZMod P))*f (b+(i:ZMod P)))
  have h (a b : ℕ) : boxMean P n (corners (progressionSeq f 1 z) a b) =
      g (z+a) (z+b) := by
    apply congrArg (boxMean P n)
    funext j
    simp [corners,progressionSeq,add_assoc]
  simp only [h]
  have e (a : ℕ) := avg_range_shift (g (z+a)) z
  simp only [e]
  exact avg_range_shift (fun a => cycMean (g a)) z

theorem box_full (f : ZMod P → ℝ) (hn : 1 ≤ n) (z : ZMod P) :
    boxMean P n (progressionSeq f 1 z) = uniformU n f := by
  have h : shortCube f n 1 P = uniformU n f := by
    simp only [shortCube,Nat.cast_one,one_mul]
    exact vec_mod (faceMean f)
  rw [← h,short_boxes,cyc_eq]
  cases n with
  | zero => omega
  | succ n => simp only [box_full_const,avg_const univ_nonempty]

omit [NeZero P] in
theorem boxMean_congr (M n : ℕ) (f g : SeqR)
    (h : ∀ j ≤ n*(M-1), f j = g j) : boxMean M n f = boxMean M n g := by
  induction n generalizing f g with
  | zero => rw [boxMean_zero,boxMean_zero,h _ (by omega)]
  | succ n ih =>
    rw [boxMean_succ,boxMean_succ]
    unfold avg
    congr 1
    apply sum_congr rfl
    intro a ha
    dsimp only
    congr 1
    apply sum_congr rfl
    intro b hb
    apply ih
    intro j hj
    rw [Nat.succ_mul] at h
    rw [mem_range] at ha hb
    rw [corners,corners,h (a+j) (by omega),h (b+j) (by omega)]

omit [NeZero P] in
theorem boxMean_zero_fn (M n : ℕ) : boxMean M n (fun _ => 0) = 0 := by
  induction n with
  | zero => rw [boxMean_zero]
  | succ n ih =>
    rw [boxMean_succ]
    have z (a b : ℕ) : corners (fun _ => 0) a b = fun _ => 0 := by funext j; simp [corners]
    simp only [z,ih]
    simp [avg]

omit [NeZero P] in
theorem boxMean_le (M n : ℕ) (f : SeqR) (hf : ∀ i, |f i| ≤ 1) :
    boxMean M n f ≤ 1 := by
  induction n generalizing f with
  | zero => rw [boxMean_zero]; exact (le_abs_self _).trans (hf _)
  | succ n ih =>
    by_cases p : M = 0
    · simp [boxMean_succ,p,avg]
    have s := nonempty_range_iff.mpr p
    rw [boxMean_succ,← avg_const s (1:ℝ)]
    apply avg_mono
    intro a _
    rw [← avg_const s (1:ℝ)]
    apply avg_mono
    intro b _
    apply ih
    intro i
    rw [corners,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hf _)

#print axioms box_full
#print axioms boxMean_congr
end Folk
