module

public import Erdos531FolkmanBounds.Tower4.Admissible

/-! REPORT7 §5.2 line 247. All the tests in both types of free slot.
The offset is allowed only in the eliminated variable. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

theorem av_real_coe (N : ℕ) (f : ℤ → ℝ) :
    (↑(av N f) : ℂ) = av N (fun x => (f x : ℂ)) := by
  simp [av,Complex.ofReal_sum]

theorem Plane.rowAdm (W : Plane) (x : ℤ) : admissible (W.W x) :=
  ⟨W.rowPeriod x,W.μ x,W.rows x⟩

theorem Plane.J_adm (W : Plane) {N : ℕ} (hn : 0 < N) : admissible (W.J N) :=
  admissible.av hn (fun t x => W.W x t) W.cols
theorem Plane.H_adm (W : Plane) {N : ℕ} (hn : 0 < N) : admissible (W.H N) :=
  admissible.av hn W.W W.rowAdm
theorem Plane.R_adm (W : Plane) {N : ℕ} (hn : 0 < N) :
    admissible (fun x => (W.R N x : ℂ)) := by
  simp only [Plane.R,av_real_coe]
  exact admissible.av hn (fun t x => ↑(‖W.W x t‖^2 : ℝ)) (fun t => (W.cols t).square)

theorem Plane.C_adm (W : Plane) {N : ℕ} (hn : 0 < N) (m : ℕ) (b : ℤ) :
    admissible (W.C N m b) := by
  unfold Plane.C
  apply admissible.vec hn (fun x : Fin (m-1) → ℤ => fun t =>
    (∏ i, W.W (x i) (sign m i * t)) *
     W.W ((∑ i : Fin (m-1), sign m i * x i)-b) (-t))
  intro x
  apply admissible.mul
  · exact admissible.product univ (fun i : Fin (m-1) => fun t => W.W (x i) (sign m i*t))
      (fun i => (W.rowAdm (x i)).dilate _)
  simpa only [neg_one_mul] using
    (W.rowAdm ((∑ i : Fin (m-1), sign m i * x i)-b)).dilate (-1)

def Varies (G : ℤ → Plane) := ∀ x t, admissible (fun y => (G y).W x t)

theorem Varies.J {G : ℤ → Plane} (h : Varies G) {N : ℕ} (hn : 0 < N) (x : ℤ) :
    admissible (fun y => (G y).J N x) :=
  admissible.av hn (fun t y => (G y).W x t) (fun t => h x t)
theorem Varies.H {G : ℤ → Plane} (h : Varies G) {N : ℕ} (hn : 0 < N) (t : ℤ) :
    admissible (fun y => (G y).H N t) :=
  admissible.av hn (fun x y => (G y).W x t) (fun x => h x t)
theorem Varies.R {G : ℤ → Plane} (h : Varies G) {N : ℕ} (hn : 0 < N) (x : ℤ) :
    admissible (fun y => ((G y).R N x : ℂ)) := by
  simp only [Plane.R,av_real_coe]
  exact admissible.av hn (fun t y => ↑(‖(G y).W x t‖^2 : ℝ)) (fun t => (h x t).square)
theorem Varies.C {G : ℤ → Plane} (h : Varies G) {N : ℕ} (hn : 0 < N)
    (m : ℕ) (b t : ℤ) : admissible (fun y => (G y).C N m b t) := by
  unfold Plane.C
  apply admissible.vec hn (fun x : Fin (m-1) → ℤ => fun y =>
    (∏ i, (G y).W (x i) (sign m i * t)) *
     (G y).W ((∑ i : Fin (m-1), sign m i * x i)-b) (-t))
  intro x
  exact (admissible.product univ
    (fun i : Fin (m-1) => fun y => (G y).W (x i) (sign m i*t))
    (fun i => h _ _)).mul (h _ _)

inductive TestKind
  | J | H | R | C3 | C4 | C6
  deriving DecidableEq

instance : Fintype TestKind where
  elems := {.J,.H,.R,.C3,.C4,.C6}
  complete := by intro i; cases i <;> simp

def TestKind.eval (W : Plane) (N : ℕ) : TestKind → ℤ → ℂ
  | .J => W.J N
  | .H => W.H N
  | .R => fun x => W.R N x
  | .C3 => W.C N 3 0
  | .C4 => W.C N 4 0
  | .C6 => W.C N 6 0

theorem TestKind.adm (i : TestKind) (W : Plane) {N : ℕ} (hn : 0 < N) :
    admissible (i.eval W N) := by
  cases i
  · exact W.J_adm hn
  · exact W.H_adm hn
  · exact W.R_adm hn
  · exact W.C_adm hn _ _
  · exact W.C_adm hn _ _
  · exact W.C_adm hn _ _

theorem TestKind.varies (i : TestKind) {G : ℤ → Plane} (h : Varies G)
    {N : ℕ} (hn : 0 < N) (t : ℤ) : admissible (fun y => i.eval (G y) N t) := by
  cases i
  · exact h.J hn _
  · exact h.H hn _
  · exact h.R hn _
  · exact h.C hn _ _ _
  · exact h.C hn _ _ _
  · exact h.C hn _ _ _

def TestKind.weight (wx wt : ℕ) : TestKind → ℕ
  | .J | .R => wx
  | _ => wt

theorem tests_intro {W : Plane} {N : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (big : r⁻¹^(10^8:ℕ) ≤ N)
    (flat : ∀ i : TestKind, variance N (i.eval W N) ≤ r^(10^6:ℕ))
    (gap : 10*r ≤ av N (fun x => W.R N x - ‖W.J N x‖^2))
    (stable : ∀ L ∈ lengths N r, ∀ T ∈ lengths N r,
      W.mean 1 1 L T ≤ W.mean 1 1 N N + r^500) : Tests W N r := by
  refine ⟨hr,sm,big,flat .J,flat .H,flat .R,?_,gap,stable⟩
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact flat .C3
  · exact flat .C4
  · exact flat .C6
#print axioms TestKind.varies
#print axioms TestKind.adm
end Folk
