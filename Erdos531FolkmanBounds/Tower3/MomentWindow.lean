module

public import Erdos531FolkmanBounds.Tower3.MomentTranslate

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k m H D : ℕ} {ι : Type}

theorem pick {α : Type} {E : Expect α} (d : Draw E) (f : α → ℝ) :
    ∃ x, E f ≤ f x := by
  induction d with
  | point a => exact ⟨a,le_rfl⟩
  | @scalar N hn K _ ih =>
    obtain ⟨i,_,h⟩ := exists_max_image (box N) (fun j => K j f) ⟨0,by simp [box]⟩
    obtain ⟨x,hx⟩ := ih i
    exact ⟨x,(av_mono h).trans ((av_const hn _).le.trans hx)⟩
  | @vector N m hn K _ ih =>
    have h : (xs N m).Nonempty :=
      ⟨0,Fintype.mem_piFinset.mpr fun i => by simp [box]⟩
    obtain ⟨i,_,b⟩ := exists_max_image (xs N m) (fun j => K j f) h
    obtain ⟨x,hx⟩ := ih i
    exact ⟨x,(vec_mono_box (fun j hj => b j (Fintype.mem_piFinset.mpr hj))).trans
      ((vec_const m hn _).le.trans hx)⟩

theorem select_window {E : Expect (Grid k m H D)} {F : ι → Test k m} {τ δ : ℝ}
    (h : Output F τ H D E) (f : Tup m → ℝ) (g : Grid k m H D → Tup m → ℝ)
    (unit : UnitTest f) (nn : ∀ w x, 0 ≤ g w x) (hp : 0 ≤ δ)
    (good : ∀ w x, Good F τ w x → f x ≤ g w x + δ) :
    ∃ w : Grid k m H D, vecAv H f ≤ w.mean (g w) + δ + 2*τ := by
  let u (w : Grid k m H D) := w.mean f
  let v (w : Grid k m H D) := w.mean (g w)
  let bad (w : Grid k m H D) (x : Tup m) := flag (¬ Good F τ w x)
  let a (w : Grid k m H D) := w.mean (bad w)
  have loss : E u ≤ E v + E a + δ := by
    rw [← h.draw.add]
    apply h.draw.loss
    intro w
    unfold u v a Grid.mean
    rw [← vec_add]
    apply vec_loss w.len
    intro n
    let x := w.atIndex n
    change f x ≤ g w x + bad w x + δ
    by_cases t : Good F τ w x
    · simpa [bad,flag,t] using good w x t
    simp only [bad,flag,ite_eq_left t]
    linarith [(abs_le.mp (unit x)).2,nn w x]
  have marg : vecAv H f ≤ E u + τ := by
    let r (x : Tup m) := -f x
    have neg : UnitTest r := fun x => by simpa [r] using unit x
    have b := h.marginal r neg
    have z (w : Grid k m H D) : u w + w.mean r = 0 := by
      unfold u Grid.mean r
      rw [← vec_add]
      simp [vecAv]
    have q := h.draw.add u (fun w => w.mean r)
    simp only [z,h.draw.const] at q
    have t : vecAv H f + vecAv H r = 0 := by rw [← vec_add]; simp [r,vecAv]
    linarith
  obtain ⟨w,hw⟩ := pick h.draw v
  refine ⟨w,?_⟩
  change vecAv H f ≤ v w + δ + 2*τ
  have ha : E a ≤ τ := h.failure
  linarith

#print axioms pick
#print axioms select_window
end Folk.Moment
