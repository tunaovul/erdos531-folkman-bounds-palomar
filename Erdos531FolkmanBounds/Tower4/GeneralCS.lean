module

public import Erdos531FolkmanBounds.Tower4.TranslateCS

/-! REPORT7 §7 line 357. Generalized von Neumann bound with a chosen
direction for each factor. Empty classes are allowed. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {n P : ℕ} [NeZero P]

def doubleAt {X : Type} [Add X] (g : X → ℝ) (t : X) (x : X) := g x*g (x+t)

theorem uniformU_diff (f : ZMod P → ℝ) (n : ℕ) :
    uniformU (n+1) f = avg univ (fun t => uniformU n (doubleAt f t)) := by
  rw [uniformU,avg_join]
  apply congrArg (avg _)
  funext t
  apply congrArg (avg _)
  funext h
  apply congrArg cycMean
  funext z
  rw [vertices_succ]
  simp only [Fin.cons_succ,Fin.cons_zero,vertices,doubleAt,prod_mul_distrib,
    add_right_comm z _ t]

theorem uniformU_zero (f : ZMod P → ℝ) : uniformU 0 f = avg univ f := by
  rw [uniformU,avg_zero,faceMean,vertices_zero,cyc_eq]

variable {X α : Type} [Fintype X] [AddCommGroup X]

def Invariant (v : ZMod P →+ X) (g : X → ℝ) := ∀ x t, g (x+v t) = g x
omit [NeZero P] [Fintype X] in
theorem Invariant.doubled {v : ZMod P →+ X} {g : X → ℝ} (a : Invariant v g) (x : X) :
    Invariant v (doubleAt g x) := by
  intro y t
  rw [doubleAt,doubleAt,a,add_right_comm y,a]

def UniformForm (L : X → ZMod P) :=
  ∀ g : ZMod P → ℝ, avg univ (fun x => g (L x)) = avg univ g

theorem general_cs (L : X → ZMod P) (uniform : UniformForm L)
    (v : Fin n → ZMod P →+ X) (dir : ∀ i x t, L (x + v i t) = L x + t)
    (f : ZMod P → ℝ) (s : Finset α) (G : α → X → ℝ)
    (b : ∀ a ∈ s, ∀ x, |G a x| ≤ 1)
    (kill : ∀ a ∈ s, ∃ i, Invariant (v i) (G a)) :
    (avg univ (fun x => f (L x) * ∏ a ∈ s, G a x))^(2^n) ≤ uniformU n f := by
  classical
  induction n generalizing f s G with
  | zero =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun a h => by
      obtain ⟨i,_⟩ := kill a h
      exact Fin.elim0 i
    simp only [e,prod_empty,mul_one,pow_zero,pow_one,uniformU_zero,uniform f,le_refl]
  | succ n ih =>
    let p a := Invariant (v 0) (G a)
    let r := s.filter (fun a => ¬ p a)
    let F (x : X) := f (L x) * ∏ a ∈ r, G a x
    let g (x : X) := ∏ a ∈ s.filter p, G a x
    have split (x : X) : f (L x) * ∏ a ∈ s, G a x = F x * g x := by
      unfold F g r
      rw [mul_assoc,mul_comm (∏ a ∈ s.filter (fun a => ¬ p a), G a x),
        prod_filter_mul_prod_filter_not]
    have gb (x) : |g x| ≤ 1 := by
      unfold g
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun a h => b _ (mem_filter.mp h).1 _)
    have gi : Invariant (v 0) g := by
      intro x t
      exact prod_congr rfl fun a h => (show Invariant (v 0) (G a) from (mem_filter.mp h).2) x t
    simp only [split]
    rw [pow_succ',pow_mul,uniformU_diff]
    apply (pow_le_pow_left₀ (sq_nonneg _) (cs_step (v 0) F g gb gi) _).trans
    apply (avg_pow_two univ_nonempty _ _).trans
    apply avg_mono
    intro t _
    have e (x : X) : F x * F (x + v 0 t) =
        doubleAt f t (L x) * ∏ a ∈ r, doubleAt (G a) (v 0 t) x := by
      simp only [F,doubleAt,dir,prod_mul_distrib]
      ring
    simp only [e]
    apply ih (fun i => v i.succ) (fun i => dir i.succ) (doubleAt f t) r
      (fun a => doubleAt (G a) (v 0 t))
    · intro a h x
      have u := b a (mem_filter.mp h).1
      rw [doubleAt,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (u _)).trans (u _)
    intro a h
    obtain ⟨i,d⟩ := kill a (mem_filter.mp h).1
    cases i using Fin.cases with
    | zero => exact ((mem_filter.mp h).2 d).elim
    | succ i => exact ⟨i,d.doubled _⟩
#print axioms general_cs
end Folk
