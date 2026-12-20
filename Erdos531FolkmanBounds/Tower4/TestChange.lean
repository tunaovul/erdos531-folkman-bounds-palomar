module

public import Erdos531FolkmanBounds.Tower4.Homogeneous

/-! REPORT7 §5.2 line 251. Changing the integrated slots of the six
tests, and then the displayed slot. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def moment (j : Bool) (z : ℂ) : ℝ := if j then ‖z‖^2 else z.re

theorem admissible.moment {f : ℤ → ℂ} (hf : admissible f) (j : Bool) :
    ∃ g : ℤ → ℂ, admissible g ∧ ∀ x, Folk.moment j (f x) = (g x).re := by
  cases j
  · exact ⟨f,hf,fun _ => rfl⟩
  exact ⟨_,hf.square,fun _ => rfl⟩

theorem UnitReal.sq {z : ℂ} (h : UnitReal z) : ‖z‖^2 = z.re^2 := by
  conv => lhs; rw [← h.2.2,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem UnitReal.cost {z w : ℂ} (hz : UnitReal z) (hw : UnitReal w)
    {s : ℝ} (hs : 0 ≤ s) (loss : z.re ≤ w.re + s) (j : Bool) :
    moment j z ≤ moment j w + 2*s := by
  cases j
  · simp only [moment,Bool.false_eq_true,ite_false]
    linarith
  simp only [moment,ite_true,hz.sq,hw.sq]
  nlinarith [mul_le_mul_of_nonneg_right loss (add_nonneg hz.1 hw.1),
    mul_le_mul_of_nonneg_left (add_le_add hz.2.1 hw.2.1) hs]

theorem TestKind.real (i : TestKind) (W : Plane) (N : ℕ) (t : ℤ) :
    UnitReal (i.eval W N t) := by
  cases i
  · exact (W.rowAdm t).realMean N
  · exact (W.cols t).realMean N
  · change UnitReal (↑(av N (fun u => ‖W.W t u‖^2) : ℝ))
    rw [av_real_coe]
    exact (W.rowAdm t).square.realMean N
  · exact C_real W (n := 2) (by decide) _ _
  · exact C_real W (n := 3) (by decide) _ _
  · exact C_real W (n := 5) (by decide) _ _

theorem TestKind.inner (i : TestKind) (W : Plane) {N M Q P : ℕ} {s : ℝ}
    (hn : 0 < N) (hm : 0 < M) (hs : 0 ≤ s)
    (fx : (Q:ℝ)*M ≤ s*N) (ft : (P:ℝ)*M ≤ s*N) (u : ℤ) :
    (i.eval W N ((i.weight Q P : ℕ)*u)).re ≤
    (i.eval (W.zoom Q P) M u).re + 10*s := by
  cases i
  · exact ((W.rowAdm (Q*u)).change hn hm hs ft).trans (add_le_add le_rfl (by linarith))
  · exact ((W.cols (P*u)).change hn hm hs fx).trans (add_le_add le_rfl (by linarith))
  · simp only [eval,weight,Plane.R,av_real_coe]
    exact ((W.rowAdm (Q*u)).square.change hn hm hs ft).trans (add_le_add le_rfl (by linarith))
  · exact (C_change W (n := 2) (by decide) P hn hm hs fx u).trans
      (add_le_add le_rfl (by push_cast; linarith))
  · exact (C_change W (n := 3) (by decide) P hn hm hs fx u).trans
      (add_le_add le_rfl (by push_cast; linarith))
  · exact (C_change W (n := 5) (by decide) P hn hm hs fx u).trans
      (add_le_add le_rfl (by push_cast; linarith))

def TestKind.stat (i : TestKind) (j : Bool) (W : Plane) (N : ℕ) :=
  av N fun u => moment j (i.eval W N u)

def TestKind.frozen (i : TestKind) (j : Bool) (W : Plane) (N M Q P : ℕ) :=
  av M fun u => moment j (i.eval W N ((i.weight Q P : ℕ)*u))

theorem TestKind.change (i : TestKind) (j : Bool) (W : Plane) {N M Q P : ℕ} {s : ℝ}
    (hn : 0 < N) (hm : 0 < M) (hs : 0 ≤ s)
    (fx : (Q:ℝ)*M ≤ s*N) (ft : (P:ℝ)*M ≤ s*N) :
    i.stat j W N ≤ i.frozen j W N M Q P + 2*s ∧
    i.frozen j W N M Q P ≤ i.stat j (W.zoom Q P) M + 20*s := by
  constructor
  · obtain ⟨g,hg,h⟩ := (i.adm W hn).moment j
    have fit : ((i.weight Q P:ℕ):ℝ)*M ≤ s*N := by
      cases i <;> first | exact fx | exact ft
    simp only [stat,frozen,h,av_re]
    exact hg.change hn hm hs fit
  unfold frozen stat
  rw [← av_const hm (20*s),← av_add]
  apply av_mono
  intro u _
  apply ((i.real _ _ _).cost (i.real _ _ _) (by positivity) (i.inner W hn hm hs fx ft u) j).trans
  exact add_le_add le_rfl (by linarith)

theorem TestKind.var_stat (i : TestKind) {G : ℤ → Plane} (h : Varies G)
    {N : ℕ} (hn : 0 < N) (j : Bool) :
    ∃ g : ℤ → ℂ, admissible g ∧ ∀ x, i.stat j (G x) N = (g x).re := by
  choose f hf eq using fun t => (i.varies h hn t).moment j
  refine ⟨_,admissible.av hn f hf,fun x => ?_⟩
  simp only [stat,eq,av_re]

#print axioms TestKind.change
#print axioms TestKind.var_stat
end Folk
