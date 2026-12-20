module

public import Erdos531FolkmanBounds.Tower3.AlignConditional

/-! Realize the moved law as a finite mixture of windows satisfying (2). -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

theorem vec_mono_box {N m : ℕ} {f g : Tup m → ℝ}
    (h : ∀ x, (∀ j, x j ∈ box N) → f x ≤ g x) :
    vecAv N f ≤ vecAv N g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Fintype.mem_piFinset.mp hi))
    (prod_nonneg fun _ _ => D_nn _ _)

namespace Frame
variable {m k J H D D' : ℕ} {ι : Type} {τ δ ε : ℝ} (e : Frame m)

variable {e} (room : e.Room k H D D' ε)

def finish (room : e.Room k H D D' ε) (g : Grid k m e.L D') (i : ℤ) (v : Tup m) :
    Grid k (m+1) H D where
  w := e.z i (g.atIndex v)
  q := e.Q*g.q
  T := g.T.sqrt
  step := Nat.mul_pos e.step g.step
  len := Nat.sqrt_pos.mpr g.len
  upper := room.upper g
  lower := room.lower g

theorem finish_point (g : Grid k m e.L D') (i h : ℤ) (v t : Tup m) :
    (finish room g i v).atIndex (join h t) =
      e.z (i + (g.q : ℤ)*h) (g.atIndex (v+t)) := by
  funext j
  cases j using Fin.cases <;>
    simp [Grid.atIndex,finish,z,x,y,affine] <;> ring

def lastDraw (room : e.Room k H D D' ε) (g : Grid k m e.L D') :
    Expect (Grid k (m+1) H D) := fun f =>
  av e.V fun i => vecAv g.T fun v => f (finish room g i v)

theorem last_draw (g : Grid k m e.L D') : Draw (lastDraw room g) := by
  exact Draw.scalar e.horiz fun i => Draw.vector g.len fun v => Draw.point (finish room g i v)

theorem last_mean (g : Grid k m e.L D') (f : Tup (m+1) → ℝ) :
    lastDraw room g (fun w => w.mean f) = e.moved g (fun i n => f (e.z i n)) := by
  unfold lastDraw Grid.mean moved
  congr 1
  funext i
  congr 1
  funext v
  dsimp only
  rw [vec_join]
  simp only [finish_point]
  rfl

variable {F : ι → Test k (m+1)} {A : Pieces ι m} {r : Tup J}
    {M : Expect (Grid k m e.L D')}

def spill (e : Frame m) (F : ι → Test k (m+1)) (A : Pieces ι m) (δ : ℝ) (r : Tup J) :=
  vecAv e.L fun n => av e.V fun i => flag (e.Miss F A δ r i n)

theorem final_bad (g : Grid k m e.L D') :
    lastDraw room g (fun w => w.mean fun z => flag (¬ Good F τ w z)) =
      e.moved g (fun i n => flag (¬Good F τ (finish room g 0 0) (e.z i n))) := by
  rw [← last_mean room g (fun z => flag (¬Good F τ (finish room g 0 0) z))]
  unfold lastDraw
  congr 1

theorem fixed_failure (call : Output (e.batch F r) ε e.L D' M)
    (sm : e.Smooth k D' ε) (hr : ∀ t, r t ∈ box e.V) (hεδ : ε ≤ δ) :
    M (fun g => lastDraw room g fun w => w.mean fun z => flag (¬ Good F τ w z)) ≤
      (vecAv e.L fun n => av e.V fun i => flag (¬e.Ready F A H τ δ i n)) +
        e.spill F A δ r + 3*ε := by
  let p (i : ℤ) (n : Tup m) := ¬e.Ready F A H τ δ i n ∨ e.Miss F A δ r i n
  let bad (g : Grid k m e.L D') (i : ℤ) (n : Tup m) :=
    ¬Good F τ (finish room g 0 0) (e.z i n)
  have safe : ∀ g i n, i ∈ box e.V → ¬p i n → Good (e.batch F r) ε g n → ¬bad g i n := by
    intro g i n _ hp ok
    exact fun h => h (aligned room hr hεδ (not_not.mp (not_or.mp hp).1) (not_or.mp hp).2 ok)
  have eq (g : Grid k m e.L D') :
      lastDraw room g (fun w => w.mean fun z => flag (¬ Good F τ w z)) =
        e.moved g (fun i n => flag (bad g i n)) :=
    final_bad room g
  simp only [eq]
  apply (moved_bad call sm p bad safe).trans
  apply add_le_add_left
  unfold spill
  rw [← vec_add]
  apply vec_mono
  intro n
  rw [← av_add]
  exact av_mono fun i _ => flag_split fun h h' => not_or.mpr ⟨h,h'⟩

include room in
/-- The sample r is drawn before M r, which in turn precedes both centres.
The point in the final product window is evaluated only by Grid.mean. -/
theorem third_of_bounds {P : ℕ} (sm : e.Smooth k D' ε) (hεδ : ε ≤ δ)
    (calls : ∀ r : Tup J, ∃ M, Output (e.batch F r) ε e.L D' M)
    (sampling : vecAv e.V (fun r : Tup J => e.spill F A δ r) ≤ (P : ℝ)/(J+1)) :
    e.Third F A H D J P τ δ ε := by
  choose M call using calls
  let K (r : Tup J) : Expect (Grid k (m+1) H D) :=
    fun f => M r fun g => lastDraw room g f
  refine ⟨fun f => vecAv e.V fun r => K r f,
    Draw.vector e.horiz (fun r => (call r).draw.bind (last_draw room)),?_,?_⟩
  · intro f hf
    have b (r : Tup J) : K r (fun w => w.mean f) ≤ e.before f + 2*ε := by
      simp only [K,last_mean]
      exact moved_test (call r) sm (fun i n => f (e.z i n)) (fun _ _ => hf _)
    exact (vec_mono b).trans_eq (vec_const _ e.horiz _)
  · apply (vec_mono_box fun r hr => fixed_failure room (A := A) (τ := τ)
      (call r) sm hr hεδ).trans
    rw [vec_add,vec_add,vec_const _ e.horiz,vec_const _ e.horiz]
    exact add_le_add_left (add_le_add_right sampling _) _

#print axioms vec_mono_box
#print axioms finish_point
#print axioms last_draw
#print axioms last_mean
#print axioms final_bad
#print axioms fixed_failure
#print axioms third_of_bounds
end Frame
end Folk.Align
