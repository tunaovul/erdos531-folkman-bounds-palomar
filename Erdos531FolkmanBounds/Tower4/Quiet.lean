module

public import Erdos531FolkmanBounds.Tower4.CommonStep

/-! REPORT7 §5.2, lines 251–260. A quiet round would have enough
good slices to force a monitor increase on the final grid. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
variable {k n S N M p q L : ℕ} {r : ℝ}

structure Round (k p q S N M L : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/2^30
  big : r⁻¹^(10^8:ℕ) ≤ N
  large : r⁻¹^(10^8:ℕ) ≤ M
  a : Fits k p S N (tol r)
  b : Fits k q N M (tol r)
  err : (2*k+22)*ζr r ≤ τr r
  endFit : ∀ l ∈ options r, Fits k l (middle M r) L (ζr r)

namespace Round
variable (h : Round k p q S N M L r)
include h
theorem tiny : tol r ≤ ζr r := pow_le_pow_of_le_one h.pos.le (by linarith [h.small])
  (by decide : (10^8:ℕ) ≤ 2*10^8)
theorem thin : ζr r ≤ τr r := pow_le_pow_of_le_one h.pos.le (by linarith [h.small])
  (by decide : (10^7:ℕ) ≤ 10^8)
theorem one : τr r ≤ 1 := pow_le_one₀ h.pos.le (by linarith [h.small])
theorem start : Fits k p S N (ζr r) :=
  ⟨h.a.src,h.a.dst,h.a.step,h.a.nn.trans h.tiny,
    h.a.fit.trans (mul_le_mul_of_nonneg_right h.tiny (Nat.cast_nonneg _))⟩
theorem nextFit : Fits k q N M (ζr r) :=
  ⟨h.b.src,h.b.dst,h.b.step,h.b.nn.trans h.tiny,
    h.b.fit.trans (mul_le_mul_of_nonneg_right h.tiny (Nat.cast_nonneg _))⟩

theorem opt : 1 ∈ options r := by
  rw [options,mem_Icc]
  exact ⟨le_rfl,Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ ((one_le_inv₀ h.pos).mpr (by linarith [h.small])))⟩

theorem last {l : ℕ} (hl : l ∈ options r) : Fits k l M L (ζr r) := by
  have e := h.endFit l hl
  obtain ⟨a,b,_⟩ := tenth_bounds h.pos h.small h.large
  obtain ⟨_,_,t,_⟩ := scale_bounds h.pos h.small (by decide : 0 < 1000) (by decide) a
  have m : middle M r ≤ M := by unfold middle; omega
  exact ⟨h.b.dst,e.dst,e.step,e.nn,
    e.fit.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast m) e.nn)⟩

theorem full {l : ℕ} (hl : l ∈ options r) : Fits k (q*l) N L (ζr r) := by
  have c := h.last hl
  have a := h.nextFit
  refine ⟨a.src,c.dst,Nat.mul_pos a.step c.step,c.nn,?_⟩
  rw [Nat.cast_mul,mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (c.fit.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg M) (h.thin.trans h.one)))
    (by positivity : 0 ≤ (q:ℝ)^k)).trans a.fit

theorem error (nk : n ≤ k) : (2*n+22)*ζr r ≤ τr r := by
  apply le_trans _ h.err
  apply mul_le_mul_of_nonneg_right _ h.start.nn
  gcongr

theorem fitsPlane (Z : Face k n) :
    StepFits (q^Z.wx) (q^Z.wt) M N r ∧ (↑(q^Z.wx*q^Z.wt:ℕ):ℝ)*M ≤ tol r*N := by
  have z := Z.budget
  have a := h.b.step
  have u := h.b.fit.trans (mul_le_mul_of_nonneg_right (h.tiny.trans h.thin) (Nat.cast_nonneg N))
  refine ⟨⟨by positivity,by positivity,?_,h.large⟩,?_⟩
  · rw [Nat.cast_max,max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact max_le (fit_pow a u (by omega)) (fit_pow a u (by omega))
  rw [← pow_add]
  exact fit_pow a h.b.fit (by omega)

end Round

namespace Face
variable (Z : Face k n)

theorem quiet_bounds {l : ℕ} (h : Round k p q S N M L r) (nk : n ≤ k)
    (hl : l ∈ options r) (still : Z.Still p q l S L (τr r)) (i : TestKind) (j : Bool) :
    (((Z.zoom p).zoom q).zoom l).stat i j L ≤ (Z.zoom p).mixed i j N M q + 3*τr r ∧
    ((Z.zoom p).zoom q).stat i j M ≤ (Z.zoom p).mixed i j N M q + 4*τr r := by
  have z := h.start.nn
  have e := h.error nk
  have a := Z.change i j h.start.src h.start.dst h.start.step z h.start.fit
  have b := (Z.zoom p).before h.nextFit i j
  have c := h.last hl
  have d := ((Z.zoom p).zoom q).change i j c.src c.dst c.step z c.fit
  have f := still i j
  constructor <;> linarith

theorem quiet_gap (h : Round k p q S N M L r) (nk : n ≤ k)
    (still : Z.Still p q 1 S L (τr r)) (gap : 200*r < (Z.zoom p).gap N) :
    100*r ≤ vecAv M (fun y => ((Z.zoom p).W (stretch Z.wy q y)).gap N) := by
  have c := Z.control h.start h.nextFit (h.last h.opt) (h.error nk) still
  have a := (Z.zoom p).before h.nextFit .R false
  have b := c.recompute .J true
  have eq : vecAv M (fun y => ((Z.zoom p).W (stretch Z.wy q y)).gap N) =
      (Z.zoom p).mixed .R false N M q - (Z.zoom p).mixed .J true N M q := by
    simp [Plane.gap,mixed,TestKind.stat,moment,TestKind.eval,av_sub,vec_sub,zoom]
  rw [eq]
  rw [gap_eq] at gap
  have s : τr r ≤ r := (pow_le_pow_of_le_one h.pos.le (by linarith [h.small])
    (by decide : 1 ≤ 10^7)).trans_eq (pow_one _)
  linarith [h.start.nn,h.error nk,h.pos]

theorem quiet_stable (h : Round k p q S N M L r) (nk : n ≤ k)
    (still : Z.Still p q 1 S L (τr r)) (U : ℕ) (hu : U ∈ lengths N r)
    (V : ℕ) (hv : V ∈ lengths N r) :
    vecAv M (fun y => ((Z.zoom p).W (stretch Z.wy q y)).mean 1 1 U V) ≤
    vecAv M (fun y => ((Z.zoom p).W (stretch Z.wy q y)).mean 1 1 N N) + 10*τr r := by
  have a := (Z.quiet_bounds h nk h.opt still .J false).2
  obtain ⟨u,_,fu⟩ := length_fits h.pos h.small h.big hu
  obtain ⟨v,_,fv⟩ := length_fits h.pos h.small h.big hv
  have z := Z.budget
  have b : vecAv M (fun y => ((Z.zoom p).W (stretch Z.wy q y)).mean 1 1 U V) ≤
      ((Z.zoom p).zoom q).stat .J false M + 4*ζr r := by
    apply vec_loss h.b.dst
    intro y
    change _ ≤ TestKind.J.stat false (((Z.zoom p).W (stretch Z.wy q y)).zoom
      (q^Z.wx) (q^Z.wt)) M + _
    rw [TestKind.stat_zoom]
    exact mean_contract _ u v h.b.dst h.b.dst h.start.nn
      (Or.inr ((fit_pow h.b.step h.b.fit (show Z.wx ≤ k by omega)).trans fu))
      (Or.inr ((fit_pow h.b.step h.b.fit (show Z.wt ≤ k by omega)).trans fv))
  have t : vecAv M (fun y => ((Z.zoom p).W (stretch Z.wy q y)).mean 1 1 N N) =
      (Z.zoom p).mixed .J false N M q := by
    simp only [mixed,TestKind.stat_J]; rfl
  rw [t]
  linarith [h.thin,h.start.nn]

#print axioms quiet_gap
#print axioms quiet_stable
end Face
end Folk
