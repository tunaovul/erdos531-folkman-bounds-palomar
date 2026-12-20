module

public import Erdos531FolkmanBounds.Tower4.Quiet

/-! REPORT7 §5.2 line 260. Contradiction at the stopping round. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
namespace Face

variable {k n S N M p q L : ℕ} {r : ℝ} (Z : Face k n)
def Ready (h : Round k p q S N M L r) :=
  (∀ i, (Z.derived h.a.src (some i)).var p N ≤ τr r) ∧
    ((Z.zoom p).derived h.b.src none).var q M ≤ τr r

theorem quiet_slices (h : Round k p q S N M L r) (nk : n ≤ k)
    (flat : Z.Ready h) (still : Z.Still p q 1 S L (τr r)) (gap : 200*r < (Z.zoom p).gap N) :
    Slices (vecLaw h.b.dst n) (fun y => (Z.zoom p).W (stretch Z.wy q y))
      N (q^Z.wx) (q^Z.wt) M r := by
  have c := Z.control h.start h.nextFit (h.last h.opt) (h.error nk) still
  obtain ⟨f,d⟩ := h.fitsPlane Z
  exact ⟨h.pos,h.small,h.big,f,d,Z.quiet_gap h nk still gap,
    fun i => Z.recomputed (h.start.nn.trans h.thin) h.a.src h.b.src h.b.dst c i (flat.1 i),
    ((Z.zoom p).offset h.b.src q h.b.dst).trans flat.2,Z.quiet_stable h nk still⟩

theorem final_y {l : ℕ} (h : Round k p q S N M L r) (nk : n ≤ k) (hl : l ∈ options r) :
    vecAv M (fun y => (Z.W (stretch Z.wy q y)).mean ((q*l)^Z.wx) ((q*l)^Z.wt) L L) ≤
    ((Z.zoom q).zoom l).stat .J false L + τr r := by
  have a := h.last hl
  let G (y : Tup n) := (Z.W (stretch Z.wy q y)).zoom ((q*l)^Z.wx) ((q*l)^Z.wt)
  have m (y : Tup n) (j : Fin n) : Varies (fun t => G (Function.update y j t)) := by
    intro x t
    simp only [G,stretch_update,Plane.zoom]
    exact (Z.varies _ _ _ _).dilate _
  have b := vec_change a.src a.dst a.step a.nn a.fit
    (f := fun y => TestKind.J.stat false (G y) L)
    (fun y i => TestKind.J.var_stat (m y i) a.dst false) Z.wy Z.wy_le
  rw [zoom_mul]
  have eq (y : Tup n) : G (stretch Z.wy l y) = (Z.zoom (q*l)).W y := by
    simp only [G,zoom,stretch_mul]
  simp only [eq] at b
  simp only [G,TestKind.stat_zoom] at b
  have e : (n:ℝ)*(2*ζr r) ≤ τr r := by linarith [a.nn,h.error nk]
  exact b.trans (add_le_add le_rfl e)

theorem no_stop (h : Round k p q S N M L r) (nk : n ≤ k) (flat : Z.Ready h)
    (still : ∀ l ∈ options r, Z.Still p q l S L (τr r)) :
    (Z.zoom p).gap N ≤ 200*r := by
  by_contra! gap
  have a := Z.quiet_slices h nk flat (still _ h.opt) gap
  obtain ⟨l,hl,good⟩ := a.common
  have b := Z.budget
  have t := a.benefit Z.px (by omega) (by omega) (h.endFit l hl) (h.full hl) good
  have w := (Z.zoom p).final_y h nk hl
  have c := (Z.quiet_bounds h nk hl (still l hl) .J false).1
  let X := Z.zoom p
  have g : X.mixed .J false N M q + r^571 ≤ ((X.zoom q).zoom l).stat .J false L + τr r := by
    simp only [mixed,TestKind.stat_J]
    exact t.trans w
  change ((X.zoom q).zoom l).stat .J false L ≤ X.mixed .J false N M q + 3*τr r at c
  have p := h.pos
  unfold τr at g c
  linarith [pow_gap p h.small (show 571 < 10^7 by decide),pow_pos p (10^7)]

#print axioms no_stop
end Face
end Folk
