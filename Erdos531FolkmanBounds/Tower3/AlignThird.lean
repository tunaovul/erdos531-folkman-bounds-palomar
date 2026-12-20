module

public import Erdos531FolkmanBounds.Tower3.AlignShift

/-! 531D, sampling the intercepts through output distribution.
The only recursive input is alignment with one fewer base variable. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align
namespace Frame
variable {m k J H D D' : ℕ} {ι : Type} {τ δ ε : ℝ} (e : Frame m)

variable {e}

theorem reorder (g : Grid k m e.L D') (f : ℤ → Tup m → ℝ) :
    e.moved g f =
    av g.T.sqrt fun h => vecAv g.T.sqrt fun t =>
      vecAv g.T fun v => av e.V fun i =>
        f (i + (g.q : ℤ)*h) (g.atIndex (v+t)) := by
  unfold moved
  simp_rw [← vec_swap g.T g.T.sqrt]
  rw [av_swap]
  congr 1
  funext h
  rw [vec_swap]
  simp_rw [vec_swap g.T.sqrt e.V, vec_comm g.T g.T.sqrt]

theorem smooth (room : e.Room k H D D' ε) : e.Smooth k D' ε := by
  intro g f hf
  have ht := Nat.sqrt_pos.mpr g.len
  rw [reorder]
  let a (v : Tup m) := av e.V fun i => f i (g.atIndex v)
  have ha : UnitTest a := fun v => av_unit e.horiz fun i => hf i _
  apply le_trans _ (av_const ht _).le
  apply av_mono
  intro h hh
  apply le_trans _ (vec_const m ht _).le
  apply vec_mono_box
  intro t ht'
  have b := vec_loss g.len fun v : Tup m =>
    shift_box e.horiz (f := fun i => f i (g.atIndex (v+t))) (fun i => hf i _) hh g.q
  apply b.trans
  change vecAv g.T (fun v => a (v+t)) + _ ≤ vecAv g.T a + ε
  linarith only [shift_vec g.len ha ht',room.cost g]

theorem third [Fintype ι] {P s W : ℕ} {F : ι → Test k (m+1)} {A : Pieces ι m}
    (ih : Alignment k m) (hk : 2 ≤ k) (hm : m < k)
    (hs : 0 < s) (size : Fintype.card ι * J ≤ s) (hw : 2^20 ≤ W)
    (large : 2^(divisor k m s W ^ 2) ≤ e.L)
    (room : e.Room k H D (divisor k m s W) (1 / W))
    (hδ : 1 / (W : ℝ) ≤ δ) (bound : ∀ y, ∑ j, (A y j).card ≤ P) :
    e.Third F A H D J P τ δ (1 / W) := by
  apply third_of_bounds room (smooth room) hδ _ (e.sampling F A bound δ J)
  intro r
  exact ih s W e.L (e.batch F r) hk hm hs
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using size) hw large

#print axioms reorder
#print axioms smooth
#print axioms third
end Frame
end Folk.Align
