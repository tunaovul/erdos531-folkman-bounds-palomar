module

public import Erdos531FolkmanBounds.Tower4.Vectors

/-! REPORT7 §5.2 line 253. Tensorization of variance. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {n N : ℕ}
def slotVar (N : ℕ) (f : Tup n → ℂ) (i : Fin n) :=
  vecAv N fun x => variance N fun t => f (Function.update x i t)

theorem join_update_zero (x : Tup n) (u t : ℤ) :
    Function.update (join u x) 0 t = join t x := by
  funext i
  cases i using Fin.cases <;> simp

theorem join_update_succ (x : Tup n) (u t : ℤ) (i : Fin n) :
    Function.update (join u x) i.succ t = join u (Function.update x i t) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),join_zero,join_zero]
  | succ j =>
    by_cases h : j = i
    · simp [h]
    simp [Function.update_of_ne h,Function.update_of_ne (show j.succ ≠ i.succ from fun e => h (Fin.succ_injective n e))]

theorem var_mixture (hn : 0 < N) (f : ℤ → Tup n → ℂ) :
    variance N (fun t => vecAv N (f t)) ≤
    vecAv N (fun x => variance N (fun t => f t x)) := by
  simp only [← variance_eq hn]
  rw [← vec_swap]
  apply av_mono
  intro t _
  rw [vec_swap,← vec_sub]
  exact vec_jensen hn _

theorem slot_first (hn : 0 < N) (f : Tup (n+1) → ℂ) :
    slotVar N f 0 = vecAv N (fun x : Tup n => variance N fun t => f (join t x)) := by
  rw [slotVar,vec_join]
  simp only [join_update_zero,av_const hn]

theorem slot_tail (N : ℕ) (f : Tup (n+1) → ℂ) (i : Fin n) :
    slotVar N f i.succ = av N (fun u => slotVar N (fun y => f (join u y)) i) := by
  rw [slotVar,vec_join]
  simp only [join_update_succ,slotVar]

theorem tensorize (hn : 0 < N) (f : Tup n → ℂ) :
    vecVar N f ≤ ∑ i, slotVar N f i := by
  induction n with
  | zero => simp [vecVar,vec_zero]
  | succ n ih =>
    let g (t : ℤ) (x : Tup n) := f (join t x)
    have b : av N (fun t => vecVar N (g t)) ≤ ∑ i : Fin n, slotVar N f i.succ := by
      apply (av_mono (fun t _ => ih (g t))).trans
      simp only [slot_tail,av,smul_sum,g]
      exact (sum_comm).le
    have a := var_mixture hn g
    rw [Fin.sum_univ_succ,slot_first hn]
    apply le_trans _ (add_le_add a b)
    simp only [vecVar,variance,av_sub,g]
    rw [vec_join,vec_join]
    linarith

theorem large_slot (hn : 0 < N) {f : Tup n → ℂ} {s : ℝ} (h : n*s < vecVar N f) :
    ∃ i, s < slotVar N f i := by
  by_contra! b
  have t := (tensorize hn f).trans (sum_le_sum (s := univ) fun i _ => b i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  exact h.not_ge t

#print axioms tensorize
end Folk
