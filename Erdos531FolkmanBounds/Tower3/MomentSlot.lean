module

public import Erdos531FolkmanBounds.Tower3.MomentWindow

/-! One step of (16). -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


structure Parent (m : ℕ) where
  f : Tup m → ℂ
  pd : SlotPD f
  real : ∀ x, UnitReal (f x)

namespace Parent
variable {k m H R W D T : ℕ}
def sqMean (P : Parent m) (H : ℕ) := vecAv H (fun x => (P.f x).re^2)
def mean (P : Parent m) (q M : ℕ) := vecAv M (fun x => (P.f (scale q x)).re)

variable (P : Parent (m+1))
def test (h : m < k) : Test k m where
  a := 1
  apos := by decide
  budget := by omega
  c := 1
  cpos := by decide
  shift := 0
  P t y := P.f (join t y)
  real _ _ := P.real _
  base := P.pd.tail
  axis := P.pd.nonempty
  μ z := (P.pd.nonempty z).2.choose
  spec z := by
    rw [show affine (0 : Tup m) 1 z = z by ext; simp [affine]]
    exact (P.pd.nonempty z).2.choose_spec

def partialAv (q T : ℕ) (z : Tup m) :=
  av T (fun t => P.f (join ((q:ℤ)*t) z))

theorem partial_real (q T : ℕ) (z : Tup m) : UnitReal (P.partialAv q T z) :=
  ((P.pd.nonempty z).dilate q).realMean _

theorem partial_pd (q : ℕ) (ht : 0 < T) : SlotPD (P.partialAv q T) := by
  intro x i
  exact admissible.av ht (fun j t => P.f (join ((q:ℤ)*j) (Function.update x i t)))
    (fun j => P.pd.tail _ x i)

def reduce (q : ℕ) (ht : 0 < T) : Parent m where
  f y := P.partialAv q T (scale q y)
  pd := (P.partial_pd q ht).stretching _ q
  real _ := P.partial_real _ _ _

def old (H : ℕ) (z : Tup m) := av H fun t => (P.f (join t z)).re^2

theorem old_unit (hh : 0 < H) : UnitTest (P.old H) := by
  intro z
  apply av_unit hh
  intro t
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (P.real _).1 (P.real _).2.1

theorem old_good (h : m < k) (hr : 0 < R) (hw : 5*R^2 < W)
    (g : Grid k m H D) (large : 2*R ≤ g.T)
    (z : Tup m) (good : Good (fun _ : Unit => P.test h) (Align.tol W) g z) :
    P.old H z ≤ (P.partialAv g.q g.T z).re^2 + 16*Align.tol R := by
  have ok (b) (hb : broad ((P.test h).μ z) H R b) : ‖g.q • b‖ ≤ 2/(g.T:ℝ)^2 := by
    have e := g.tight good hr hw large () hb
    change ‖g.q^1 • b‖ ≤ _ at e
    rwa [pow_one] at e
  have a := second (g.len.trans_le g.size) hr (by omega : R ≤ g.T)
    (P.pd.nonempty z).2.choose_spec ok
  have eq (t : ℤ) : (P.f (join t z)).re^2 = ‖P.f (join t z)‖^2 := by
    rw [← (P.real (join t z)).2.2,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [old,eq]
  exact a

theorem one_slot (hk : 2 ≤ k) (h : m < k) (hr : 0 < R) (hw : 5*R^2 < W)
    (big : 2^20 ≤ W) (size : 2^(divisor k m 1 W ^ 2) ≤ H)
    (long : ∀ g : Grid k m H (divisor k m 1 W), 2*R ≤ g.T) :
    ∃ g : Grid k m H (divisor k m 1 W),
      P.sqMean H ≤ (P.reduce g.q g.len).sqMean g.T + 18*Align.tol R := by
  have hh : 0 < H := lt_of_lt_of_le (by positivity) size
  obtain ⟨E,d⟩ := alignment k m 1 W H (fun _ : Unit => P.test h) hk h
    one_pos (by simp) big size
  obtain ⟨g,e⟩ := select_window d (P.old H)
    (fun w z => (P.partialAv w.q w.T z).re^2) (P.old_unit hh)
    (fun _ _ => sq_nonneg _) (by unfold Align.tol; positivity)
    (fun w => P.old_good h hr hw w (long w))
  refine ⟨g,?_⟩
  have lower := centre_vec (square_slots (P.partial_pd g.q g.len) (P.partial_real g.q g.T))
    g.T g.q g.w
  change g.mean (fun z => (P.partialAv g.q g.T z).re^2) ≤
    (P.reduce g.q g.len).sqMean g.T at lower
  have eq : P.sqMean H = vecAv H (P.old H) := by rw [sqMean,vec_join,vec_swap]; rfl
  have t : 1/(W:ℝ) ≤ Align.tol R := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show R ≤ W by nlinarith))
  rw [eq]
  linarith only [e,lower,t]

#print axioms partial_real
#print axioms partial_pd
#print axioms old_unit
#print axioms old_good
#print axioms one_slot
end Parent
end Folk.Moment
