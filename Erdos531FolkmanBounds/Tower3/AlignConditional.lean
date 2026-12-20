module

public import Erdos531FolkmanBounds.Tower3.AlignIntercept

/-! The comparison is conditional on the complete sample. E averages over
third windows only. No marginal estimate for a single such window is needed. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {α β : Type} {E : Expect α}

theorem Draw.bind (d : Draw E) {K : α → Expect β} (h : ∀ x, Draw (K x)) :
    Draw (fun f => E fun x => K x f) := by
  induction d with
  | point a => exact h a
  | scalar hn _ ih => exact Draw.scalar hn ih
  | vector hn _ ih => exact Draw.vector hn ih

theorem Draw.loss (d : Draw E) {f g : α → ℝ} {ε : ℝ} (h : ∀ x, f x ≤ g x + ε) :
    E f ≤ E g + ε := by
  induction d with
  | point a => exact h a
  | scalar hn _ ih => exact av_loss hn ih
  | vector hn _ ih => exact vec_loss hn ih

theorem Draw.add (d : Draw E) (f g : α → ℝ) :
    E (fun x => f x + g x) = E f + E g := by
  induction d with
  | point => rfl
  | scalar hn _ ih => simp only [ih,av_add]
  | vector hn _ ih => simp only [ih,vec_add]

theorem Draw.const (d : Draw E) (a : ℝ) : E (fun _ => a) = a := by
  induction d with
  | point => rfl
  | scalar hn _ ih => simp only [ih,av_const hn]
  | vector hn _ ih => simp only [ih,vec_const _ hn]

theorem av_unit {N : ℕ} (hn : 0 < N) {f : ℤ → ℝ} (h : UnitTest f) :
    |av N f| ≤ 1 := by
  exact abs_le.mpr ⟨(av_const hn (-1:ℝ)).symm.le.trans
    (av_mono fun i _ => (abs_le.mp (h i)).1),
    (av_mono fun i _ => (abs_le.mp (h i)).2).trans_eq (av_const hn _)⟩

theorem flag_unit (p : Prop) : |flag p| ≤ 1 := by unfold flag; split <;> simp

theorem flag_split {a b c : Prop} (h : ¬b → ¬c → ¬a) :
    flag a ≤ flag b + flag c := by
  by_cases hb : b
  · unfold flag; rw [ite_eq_left hb]; split_ifs <;> norm_num
  by_cases hc : c
  · unfold flag; rw [ite_eq_left hc]; split_ifs <;> norm_num
  simp [flag,hb,hc,h hb hc]

namespace Frame
variable {m k J H D D' : ℕ} {ι : Type} {τ δ ε : ℝ} (e : Frame m)

variable {e}

/-- Distribution after the auxiliary centres i₀,v₀ are drawn and a point of
the final product window is evaluated. n is still in the coordinates of L. -/
def moved (e : Frame m) (g : Grid k m e.L D') (f : ℤ → Tup m → ℝ) :=
  av e.V fun i₀ => vecAv g.T fun v₀ =>
    av g.T.sqrt fun h => vecAv g.T.sqrt fun h' =>
      f (i₀ + (g.q : ℤ)*h) (g.atIndex (v₀ + h'))

def Smooth (e : Frame m) (k D' : ℕ) (ε : ℝ) :=
  ∀ (g : Grid k m e.L D') (f : ℤ → Tup m → ℝ), (∀ i n, |f i n| ≤ 1) →
    e.moved g f ≤ g.mean (fun n => av e.V fun i => f i n) + ε

variable {F : ι → Test k (m+1)} {A : Pieces ι m} {r : Tup J}
    {M : Expect (Grid k m e.L D')}

/-- Arbitrary events in the old coordinates, including events that depend on r. -/
theorem transfer (call : Output (e.batch F r) ε e.L D' M)
    (f : ℤ → Tup m → ℝ) (hf : ∀ i n, |f i n| ≤ 1) :
    M (fun g => g.mean fun n => av e.V fun i => f i n) ≤
      (vecAv e.L fun n => av e.V fun i => f i n) + ε :=
  call.marginal (fun n => av e.V fun i => f i n) fun n =>
    av_unit e.horiz (fun i => hf i n)

theorem moved_test (call : Output (e.batch F r) ε e.L D' M)
    (sm : e.Smooth k D' ε) (f : ℤ → Tup m → ℝ) (hf : ∀ i n, |f i n| ≤ 1) :
    M (fun g => e.moved g f) ≤ (vecAv e.L fun n => av e.V fun i => f i n) + 2*ε := by
  have t := call.draw.loss (fun g => sm g f hf)
  exact t.trans (by linarith only [transfer call f hf])

/-- Both the earlier events and the fresh failure are charged under their
proper laws. The last perturbation costs ε once for their union. -/
theorem moved_bad (call : Output (e.batch F r) ε e.L D' M)
    (sm : e.Smooth k D' ε) (p : ℤ → Tup m → Prop)
    (bad : Grid k m e.L D' → ℤ → Tup m → Prop)
    (safe : ∀ g i n, i ∈ box e.V → ¬p i n → Good (e.batch F r) ε g n → ¬bad g i n) :
    M (fun g => e.moved g fun i n => flag (bad g i n)) ≤
      (vecAv e.L fun n => av e.V fun i => flag (p i n)) + 3*ε := by
  let old (n : Tup m) := av e.V fun i => flag (p i n)
  let fresh (g : Grid k m e.L D') (n : Tup m) := flag (¬Good (e.batch F r) ε g n)
  have step (g : Grid k m e.L D') :
      e.moved g (fun i n => flag (bad g i n)) ≤ g.mean old + g.mean (fresh g) + ε := by
    apply (sm g _ (fun i n => flag_unit _)).trans
    apply add_le_add_left
    unfold Grid.mean
    rw [← vec_add]
    apply vec_mono
    intro v
    let n := g.atIndex v
    change av e.V (fun i => flag (bad g i n)) ≤ old n + fresh g n
    unfold old
    rw [← av_const e.horiz (fresh g n), ← av_add]
    exact av_mono fun i hi => flag_split fun hp hg => safe g i n hi hp (not_not.mp hg)
  have t := call.draw.loss step
  rw [call.draw.add] at t
  have b : M (fun g => g.mean old) ≤ vecAv e.L old + ε :=
    transfer call (fun i n => flag (p i n)) (fun _ _ => flag_unit _)
  have c : M (fun g => g.mean (fresh g)) ≤ ε := call.failure
  change _ ≤ vecAv e.L old + _
  linarith only [b,c,t]

#print axioms Draw.bind
#print axioms Draw.loss
#print axioms Draw.add
#print axioms Draw.const
#print axioms av_unit
#print axioms flag_unit
#print axioms flag_split
#print axioms transfer
#print axioms moved_test
#print axioms moved_bad
end Frame
end Folk.Align
