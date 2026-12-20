module

public import Erdos531FolkmanBounds.Tower4.ShortMean

/-! REPORT7 §3.1 lines 102–109. High frequency energy and the graph law. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem R_old {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r) (hn : 0 < N) :
    10*r + (av N (W.J N)).re^2 ≤ av N (W.R N) := by
  have g := t.gap
  rw [av_sub] at g
  have h := mean_square hn (fun x => (W.J N x).re)
  rw [av_re] at h
  have k : av N (fun x => (W.J N x).re^2) ≤ av N (fun x => ‖W.J N x‖^2) := by
    apply av_mono
    intro x _
    linarith [Complex.sq_norm_sub_sq_re (W.J N x),sq_nonneg (W.J N x).im]
  linarith

theorem R_move {W : Plane} {N L : ℕ} {r : ℝ} (t : Tests W N r)
    (hl : 0 < L) (fit : 2*L ≤ N) (cost : 2*(N:ℝ) ≤ 3*r⁻¹^1000 * L) :
    av N (W.R N) ≤ av L (W.R N) + r^10000 := by
  have g := move_deviation t.pos t.small hl fit cost t.flatR
  rw [← av_re] at g
  simp only [Complex.ofReal_re] at g
  have h : av L (fun x => av N (W.R N) - W.R N x) ≤
      av L (fun x => |W.R N x - av N (W.R N)|) := by
    apply av_mono
    intro x _
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [av_sub,av_const hl] at h
  linarith

theorem high_energy {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r) :
    2*r ≤ av (shrink N r 1000) (highEnergy W N (r⁻¹^30000/N)) := by
  have hr := t.pos
  have sm := t.small
  obtain ⟨hl,_,fit,cost⟩ := scale_bounds hr sm (show 0 < 1000 by decide)
    (show 1000 < 10^8 by decide) t.large
  have hn : 0 < N := by omega
  have h := av_mono (N := shrink N r 1000) (fun x _ => omitted W hr sm hn x)
  rw [av_add,av_add,av_const hl] at h
  have g (b : ℕ) (m : 1 < b) : 1000000*r^b ≤ r := by
    simpa using pow_gap hr sm m
  linarith [R_old t hn,R_move t hl fit cost,low_average t rfl rfl,
    g 480 (by decide),g 10000 (by decide),g 50000 (by decide)]

def graphSet (W : Plane) (L : ℕ) :=
  (box L).biUnion fun x => (W.μ x).supp.image (fun a => (x,a))
theorem graph_mem {W : Plane} {L : ℕ} {z : Vertex} :
    z ∈ graphSet W L ↔ z.1 ∈ box L ∧ z.2 ∈ (W.μ z.1).supp := by
  obtain ⟨x,y⟩ := z
  simp [graphSet]

theorem graph_sum (W : Plane) (L : ℕ) (f : Vertex → ℝ) :
    ∑ z ∈ graphSet W L, f z = ∑ x ∈ box L, ∑ a ∈ (W.μ x).supp, f (x,a) := by
  rw [graphSet,sum_biUnion]
  · apply sum_congr rfl
    intro x _
    exact sum_image (fun _ _ _ _ h => congrArg Prod.snd h)
  intro i _ j _ h
  apply disjoint_left.mpr
  intro z mi mj
  obtain ⟨a,_,rfl⟩ := mem_image.mp mi
  obtain ⟨b,_,e⟩ := mem_image.mp mj
  exact h (congrArg Prod.fst e.symm)

def graph (W : Plane) {L : ℕ} (hl : 0 < L) : Law Vertex where
  supp := graphSet W L
  wt z := D L z.1 * (W.μ z.1).wt z.2
  nn z hz := mul_nonneg (D_nn _ _) ((W.μ _).nn _ (graph_mem.mp hz).2)
  total := by
    rw [graph_sum]
    apply le_trans _ (D_total hl).le
    apply sum_le_sum
    intro x _
    dsimp only
    rw [← mul_sum]
    exact mul_le_of_le_one_right (D_nn _ _) (W.μ x).total

theorem graph_ev (W : Plane) {L : ℕ} (hl : 0 < L) (f : Vertex → ℝ) :
    (graph W hl).ev f = av L fun x => (W.μ x).ev (fun a => f (x,a)) := by
  unfold graph Law.ev av
  dsimp only
  rw [graph_sum]
  simp [mul_sum,mul_assoc]

def high (r : ℝ) (N : ℕ) (z : Vertex) := r⁻¹^30000/N ≤ ‖z.2‖
theorem graph_energy {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r)
    (hl : 0 < shrink N r 1000) :
    2*r ≤ (graph W hl).ev (fun z => if high r N z then W.B N z else 0) := by
  rw [graph_ev]
  apply (high_energy t).trans
  apply av_mono
  intro x _
  apply Law.ev_mono
  intro a _
  unfold high
  split <;> exact le_rfl
#print axioms graph_energy
end Folk
