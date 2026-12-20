module

public import Erdos531FolkmanBounds.Tower4.Derived

/-! REPORT7 §5.2 line 251. Ordered comparisons through the three
intermediate versions of each monitor. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

structure Fits (k p N M : ℕ) (s : ℝ) : Prop where
  src : 0 < N
  dst : 0 < M
  step : 1 ≤ p
  nn : 0 ≤ s
  fit : (p:ℝ)^k*M ≤ s*N

namespace Face
variable {k n S N M p q : ℕ} {s : ℝ} (Z : Face k n)
def mixed (i : TestKind) (j : Bool) (N M q : ℕ) :=
  vecAv M fun y => i.stat j (Z.W (stretch Z.wy q y)) N

theorem before (h : Fits k p S N s) (i : TestKind) (j : Bool) :
    Z.stat i j S ≤ Z.mixed i j S N p + 2*n*s := by
  rw [show 2*n*s = n*(2*s) by ring]
  exact vec_change h.src h.dst h.step h.nn h.fit
    (f := fun y => i.stat j (Z.W y) S) (fun y l => i.var_stat (Z.varies y l) h.src j)
    Z.wy Z.wy_le

theorem inside (h : Fits k p S N s) (i : TestKind) (j : Bool) :
    Z.mixed i j S N p ≤ Z.frozen i j S N p + 2*s ∧
    Z.frozen i j S N p ≤ (Z.zoom p).stat i j N + 20*s := by
  have b := Z.budget
  have u := fun y => i.change j (Z.W (stretch Z.wy p y)) h.src h.dst h.nn
    (fit_pow h.step h.fit (show Z.wx ≤ k by omega))
    (fit_pow h.step h.fit (show Z.wt ≤ k by omega))
  exact ⟨vec_loss h.dst (fun y => (u y).1),vec_loss h.dst (fun y => (u y).2)⟩

theorem frozen_range (hn : 0 < N) (i : TestKind) (S p : ℕ) :
    0 ≤ Z.frozen i false S N p ∧ Z.frozen i false S N p ≤ 1 := by
  unfold frozen TestKind.frozen
  constructor
  · rw [← vec_const n hn (0:ℝ)]
    exact vec_mono (fun _ => av_nn fun _ _ => (i.real _ _ _).1)
  rw [← vec_const n hn (1:ℝ)]
  apply vec_mono
  intro y
  rw [← av_const hn (1:ℝ)]
  exact av_mono fun _ _ => (i.real _ _ _).2.1

theorem stat_range (hn : 0 < N) (i : TestKind) (j : Bool) :
    0 ≤ Z.stat i j N ∧ Z.stat i j N ≤ 1 := by
  have m (y : Tup n) (t : ℤ) : 0 ≤ moment j (i.eval (Z.W y) N t) ∧
      moment j (i.eval (Z.W y) N t) ≤ 1 := by
    have h := i.real (Z.W y) N t
    cases j
    · exact ⟨h.1,h.2.1⟩
    simp only [moment,ite_true,h.sq]
    exact ⟨sq_nonneg _,pow_le_one₀ h.1 h.2.1⟩
  unfold stat TestKind.stat
  constructor
  · rw [← vec_const n hn (0:ℝ)]
    exact vec_mono (fun y => av_nn fun t _ => (m y t).1)
  rw [← vec_const n hn (1:ℝ)]
  apply vec_mono
  intro y
  rw [← av_const hn (1:ℝ)]
  exact av_mono fun t _ => (m y t).2

theorem mixed_variance (hm : 0 < M) (i : TestKind) (N q : ℕ) :
    vecAv M (fun y => variance N (i.eval (Z.W (stretch Z.wy q y)) N)) ≤
      Z.mixed i true N M q - (Z.mixed i false N M q)^2 := by
  let f (y : Tup n) := i.eval (Z.W (stretch Z.wy q y)) N
  change vecAv M (fun y => variance N (f y)) ≤
    vecAv M (fun y => av N (fun t => ‖f y t‖^2)) -
      (vecAv M (fun y => av N (fun t => (f y t).re)))^2
  simp only [variance,vec_sub,av_re,vec_re]
  exact sub_le_sub_left ((sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact Complex.abs_re_le_norm _)).trans (vec_jensen hm _)) _

def Still (p q l S L : ℕ) (τ : ℝ) :=
  ∀ i j, (((Z.zoom p).zoom q).zoom l).stat i j L ≤ Z.stat i j S + τ

structure Control (p q S N M : ℕ) (τ : ℝ) : Prop where
  lower : ∀ i j, Z.frozen i j S N p ≤ (Z.zoom p).mixed i j N M q + 2*τ
  upper : ∀ i j, (Z.zoom p).mixed i j N M q ≤ Z.frozen i j S N p + 4*τ
  recompute : ∀ i j, (Z.zoom p).mixed i j N M q ≤ (Z.zoom p).stat i j N + 4*τ

theorem control {l L : ℕ} {τ : ℝ}
    (a : Fits k p S N s) (b : Fits k q N M s) (c : Fits k l M L s)
    (small : (2*n+22)*s ≤ τ) (stop : Z.Still p q l S L τ) :
    Z.Control p q S N M τ := by
  have sn := a.nn
  have u : 0 ≤ (n:ℝ)*s := by positivity
  have v : 0 ≤ τ := by linarith
  have all (i : TestKind) (j : Bool) :
      Z.frozen i j S N p ≤ (Z.zoom p).mixed i j N M q + 2*τ ∧
      (Z.zoom p).mixed i j N M q ≤ Z.frozen i j S N p + 4*τ ∧
      (Z.zoom p).mixed i j N M q ≤ (Z.zoom p).stat i j N + 4*τ := by
    have w := ((Z.zoom p).zoom q).change i j c.src c.dst c.step c.nn c.fit
    have x := Z.before a i j
    have y := (Z.zoom p).before b i j
    obtain ⟨a1,a2⟩ := Z.inside a i j
    obtain ⟨b1,b2⟩ := (Z.zoom p).inside b i j
    have z := stop i j
    exact ⟨by linarith,by linarith,by linarith⟩
  exact ⟨fun i j => (all i j).1,fun i j => (all i j).2.1,fun i j => (all i j).2.2⟩

theorem recomputed {τ : ℝ} (ht : 0 ≤ τ) (hs : 0 < S) (hn : 0 < N) (hm : 0 < M)
    (h : Z.Control p q S N M τ) (i : TestKind) (flat : (Z.derived hs (some i)).var p N ≤ τ) :
    vecAv M (fun y => variance N (i.eval ((Z.zoom p).W (stretch Z.wy q y)) N)) ≤ 9*τ := by
  apply ((Z.zoom p).mixed_variance hm i N q).trans
  rw [Z.derived_var] at flat
  obtain ⟨_,le⟩ := Z.frozen_range hn i S p
  have a := h.lower i false
  have b := h.upper i true
  have quad : (Z.frozen i false S N p)^2 ≤ ((Z.zoom p).mixed i false N M q)^2 + 4*τ := by
    nlinarith [sq_nonneg (Z.frozen i false S N p - (Z.zoom p).mixed i false N M q),
      mul_le_mul_of_nonneg_left a (Z.frozen_range hn i S p).1,
      mul_le_mul_of_nonneg_right le ht]
  linarith

#print axioms control
#print axioms recomputed
end Face
end Folk
