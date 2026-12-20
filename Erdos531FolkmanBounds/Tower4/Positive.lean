module

public import Erdos531FolkmanBounds.Tower4.High

/-! REPORT7 §3.1 lines 113–117. Character expansion in the dual plane. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Folk

variable {α β : Type}
theorem Law.ev_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    μ.ev (fun x => ν.ev (f x)) = ν.ev (fun y => μ.ev (fun x => f x y)) := by
  simp only [ev,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem Law.ev_right (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.ev (fun x => f x * c) = μ.ev f * c := by simp [ev,sum_mul,mul_assoc]

def Law.cut (μ : Law α) (p : α → Prop) : Law α where
  supp := μ.supp.filter p
  wt := μ.wt
  nn _ hx := μ.nn _ (mem_filter.mp hx).1
  total := (sum_le_sum_of_subset_of_nonneg (filter_subset p μ.supp)
    (fun _ hx _ => μ.nn _ hx)).trans μ.total

theorem Law.cut_ev (μ : Law α) (p : α → Prop) (f : α → ℝ) :
    (μ.cut p).ev f = μ.ev fun x => if p x then f x else 0 := by
  unfold cut ev
  dsimp only
  rw [sum_filter]
  simp [mul_ite]
theorem Law.cut_le (μ : Law α) (p : α → Prop) {f : α → ℝ} (nn : ∀ x, 0 ≤ f x) :
    (μ.cut p).ev f ≤ μ.ev f := by
  rw [cut_ev]
  apply ev_mono
  intro x _
  split
  · exact le_rfl
  exact nn x

def Plane.dual (W : Plane) : Plane where
  W t x := W.W x t
  μ := W.ν
  rows t := W.column t
  rowPeriod t := (W.cols t).1
  cols x := ⟨W.rowPeriod x,W.μ x,W.rows x⟩
  bounded t x := W.bounded x t

def charV (p z : Vertex) := phase (z.1 • p.2 - p.1 • z.2)
theorem charV_diff (p z w : Vertex) : charV p (z-w) = charV p z * conj (charV p w) := by
  simp only [charV,Prod.fst_sub,Prod.snd_sub,sub_smul,smul_sub,← phase_sub]
  congr 1
  abel

theorem B_char (W : Plane) {N : ℕ} (hn : 0 < N) (z : Vertex) :
    W.B N z = (graph W.dual hn).ev (fun p => (charV p z).re) := by
  rw [Plane.B,graph_ev,← av_re]
  apply sum_congr rfl
  intro t _
  dsimp only
  rw [W.column,sum_mul,Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [smul_mul_assoc,Complex.smul_re,smul_eq_mul,← phase_add,← sub_eq_add_neg]
  rfl

theorem B_symm (W : Plane) {N : ℕ} (hn : 0 < N) (z w : Vertex) :
    W.B N (z-w) = W.B N (w-z) := by
  rw [B_char W hn,B_char W hn]
  apply sum_congr rfl
  intro p _
  dsimp only
  rw [charV_diff,charV_diff,Complex.mul_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_re,Complex.conj_im,Complex.conj_im]
  ring

theorem B_form (W : Plane) {N : ℕ} (hn : 0 < N) (μ : Law Vertex) :
    μ.ev (fun z => μ.ev fun w => W.B N (z-w)) =
    (graph W.dual hn).ev (fun p =>
      (μ.ev (fun z => (charV p z).re))^2 + (μ.ev (fun z => (charV p z).im))^2) := by
  simp only [B_char W hn]
  let ν := graph W.dual hn
  have e (z) : μ.ev (fun w => ν.ev (fun p => (charV p (z-w)).re)) =
      ν.ev (fun p => μ.ev (fun w => (charV p (z-w)).re)) := Law.ev_comm _ _ _
  change μ.ev (fun z => μ.ev (fun w => ν.ev (fun p => (charV p (z-w)).re))) = _
  simp_rw [e]
  rw [Law.ev_comm μ ν]
  apply sum_congr rfl
  intro p _
  simp only [charV_diff,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,
    sub_neg_eq_add,Law.ev_add,Law.ev_mul,Law.ev_right,sq]
  rfl

theorem B_psd (W : Plane) {N : ℕ} (hn : 0 < N) (μ : Law Vertex) :
    (μ.ev (W.B N))^2 ≤ μ.ev (fun z => μ.ev fun w => W.B N (z-w)) := by
  let ν := graph W.dual hn
  let f (p) := μ.ev fun z => (charV p z).re
  have id : μ.ev (W.B N) = ν.ev f := by
    rw [show W.B N = fun z => ν.ev (fun p => (charV p z).re) from funext (B_char W hn)]
    exact Law.ev_comm _ _ _
  rw [B_form W hn,id]
  have nonneg := ν.ev_nn (f := fun p => f p ^ 2 + (ν.ev f)^2 - 2*ν.ev f*f p)
    (fun p _ => by nlinarith [sq_nonneg (f p - ν.ev f)])
  rw [Law.ev_sub,Law.ev_add,Law.ev_mul] at nonneg
  have b : (ν.ev f)^2 ≤ ν.ev (fun p => f p ^ 2) := by
    linarith [ν.ev_const (sq_nonneg (ν.ev f))]
  exact b.trans (ν.ev_mono fun _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem high_pairs {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r)
    (hn : 0 < N) (hl : 0 < shrink N r 1000) :
    let m := graph W hl
    4*r^2 ≤ m.ev (fun v => (m.cut (high r N)).ev (fun z => W.B N (z-v))) := by
  intro m
  let μ := m.cut (high r N)
  have h : 2*r ≤ μ.ev (W.B N) := by
    rw [show μ = m.cut (high r N) from rfl, Law.cut_ev]
    exact graph_energy t hl
  have bound := (pow_le_pow_left₀ (by have := t.pos; positivity) h 2).trans (B_psd W hn μ)
  rw [show 4*r^2 = (2*r)^2 by ring,Law.ev_comm m]
  exact bound.trans (μ.ev_mono fun z _ => m.cut_le _ (fun w => W.B_nn _ (z-w)))
#print axioms high_pairs
end Folk
