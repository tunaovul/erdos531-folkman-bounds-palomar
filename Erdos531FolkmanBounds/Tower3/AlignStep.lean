module

public import Erdos531FolkmanBounds.Tower3.AlignDivisor

/-! The induction step from the geometric inputs of 531D.
The number of tests in the three calls is 2s, s and s X^10 at most. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m s W H : ℕ} {ι : Type}
def tol (W : ℕ) : ℝ := 1 / W
def count (x : ℕ) := x^10
def pieces (s x : ℕ) := s*x^4

namespace Scale
variable (a : Scale k m s W H)
local notation "x" => X k s W
include a

theorem s_le : s ≤ x := (Nat.le_mul_of_pos_right s a.wpos).trans a.sw

theorem w_le : W ≤ x := (Nat.le_mul_of_pos_left W a.hs).trans a.sw

theorem cap : 0 < allowance x := pow_pos a.xpos _

theorem lists : s*2 ≤ allowance x ∧ s ≤ allowance x ∧ s*count x ≤ allowance x := by
  have u : 2 ≤ count x := ((by decide : 2 ≤ 2^20).trans a.base).trans
    (Nat.le_self_pow (by decide) _)
  have t : s*count x ≤ allowance x := by
    apply (Nat.mul_le_mul_right _ a.s_le).trans
    unfold count allowance
    rw [← pow_succ']
    exact Nat.pow_le_pow_right a.xpos (by decide)
  exact ⟨(Nat.mul_le_mul_left _ u).trans t,
    (Nat.le_mul_of_pos_right _ (by omega : 0 < count x)).trans t,t⟩

theorem accuracy : tol (precision x) ≤ tol (count x) := by
  exact one_div_le_one_div_of_le (by exact_mod_cast pow_pos a.xpos 10)
    (by exact_mod_cast Nat.pow_le_pow_right a.xpos (by decide : 10 ≤ 10^6))

theorem margin : tol W / 2 + (pieces s x : ℝ) / (count x + 1 : ℝ) +
    9*tol (precision x) ≤ tol W := by
  have hw := a.wpos
  have hv : 0 < precision x := pow_pos a.xpos _
  have hc : 40*pieces s x * W ≤ count x := by
    have h : 40 ≤ x := (by decide : 40 ≤ 2^20).trans a.base
    calc
      _ = 40 * (s*W) * x^4 := by unfold pieces; ring
      _ ≤ x*x*x^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h a.sw)
      _ ≤ count x := by
        rw [← sq,← pow_add]
        exact Nat.pow_le_pow_right a.xpos (by decide)
  have hp : 1 ≤ pieces s x := Nat.mul_pos a.hs (pow_pos a.xpos 4)
  have h : 40*W ≤ precision x :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hp)).trans
      (hc.trans (Nat.pow_le_pow_right a.xpos (by decide : 10 ≤ 10^6)))
  have u : (pieces s x : ℝ) / (count x + 1 : ℝ) ≤ tol W / 40 := by
    unfold tol
    rw [← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 40*(pieces s x : ℝ)*W ≤ count x by exact_mod_cast hc]
  have v : tol (precision x) ≤ tol W / 40 := by
    unfold tol
    rw [← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 40*(W:ℝ) ≤ precision x by exact_mod_cast h]
  have w : 0 ≤ tol W := by unfold tol; positivity
  linarith only [u,v,w]
end Scale

local notation "x" => X k s W
local notation "b" => inner k m (X k s W)

/-- The graph input. U holds the horizontal and zero-fibre tests, G is
the offset test after the first substitution, and C expresses coverage. -/
structure Geometry [Fintype ι] (F : ι → Test k (m+1)) (s W H : ℕ) where
  A : Frame.Pieces ι m
  U : ι × Bool → Test k m
  G : Pair.Tests k m H (inner k m (X k s W)) ι
  C : Tup (m+1) → Prop
  size : ∀ y, ∑ j, (A y j).card ≤ pieces s (X k s W)
  coverage : (vecAv H fun z => flag (¬C z)) ≤ tol W/2
  enough : Pair.Sufficient F A U G C (tol W) (tol (count (X k s W)))
    (tol (precision (X k s W)))

theorem step [Fintype ι] {F : ι → Test k (m+1)}
    (ih : Alignment k m) (a : Scale k m s W H) (size : Fintype.card ι ≤ s)
    (geo : Geometry F s W H) :
    ∃ M, Output F (tol W) H (divisor k (m+1) s W) M := by
  have hm : m < k := Nat.lt_of_succ_lt a.hm
  obtain ⟨M,first⟩ := ih (allowance x) (precision x) H geo.U a.hk hm a.cap
    (by rw [Fintype.card_prod,Fintype.card_bool]
        exact (Nat.mul_le_mul_right _ size).trans a.lists.1) a.prec a.reserve
  have second (g : Grid k m H b) : ∃ E, Output (geo.G g) (tol (precision x)) g.T b E :=
    ih (allowance x) (precision x) g.T (geo.G g) a.hk hm a.cap
      (size.trans a.lists.2.1) a.prec (a.first g)
  obtain ⟨E,two⟩ := Pair.two (G := geo.G) first second
  apply Pair.assemble two a.big a.cost geo.enough geo.coverage _ a.margin
  intro p d
  exact Frame.third ih a.hk hm a.cap
    ((Nat.mul_le_mul_right _ size).trans a.lists.2.2) a.prec
    (a.second p) (a.room p d) a.accuracy geo.size

def GraphStep (k m : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {s W H : ℕ} (F : ι → Test k (m+1)),
    Scale k m s W H → Fintype.card ι ≤ s → Nonempty (Geometry F s W H)

theorem induction_step (ih : Alignment k m) (graph : GraphStep k m) : Alignment k (m+1) := by
  intro ι inst s W H F hk hm hs size hw large
  have a : Scale k m s W H := ⟨hk,hm,hs,hw,large⟩
  obtain ⟨geo⟩ := graph F a size
  exact step ih a size geo

theorem induction (base : Alignment k 0) (graph : ∀ n, GraphStep k n) : Alignment k m := by
  induction m with
  | zero => exact base
  | succ n ih => exact induction_step ih (graph n)

open Scale
#print axioms s_le
#print axioms w_le
#print axioms cap
#print axioms lists
#print axioms accuracy
#print axioms margin
#print axioms step
#print axioms induction_step
#print axioms induction
end Folk.Align
