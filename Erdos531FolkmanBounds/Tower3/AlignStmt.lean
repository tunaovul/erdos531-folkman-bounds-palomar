module

public import Erdos531FolkmanBounds.Tower4.Folkman

/-! 531D, (2), (3), (12) and the conditional third call.
W is the reciprocal tolerance. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

abbrev Expect (α : Type) := (α → ℝ) → ℝ

/-- Finite mixtures. Each conditional distribution may depend on every earlier draw. -/
inductive Draw {α : Type} : Expect α → Prop
  | point (a : α) : Draw (fun f => f a)
  | scalar {N : ℕ} (h : 0 < N) {E : ℤ → Expect α} (d : ∀ i, Draw (E i)) :
      Draw (fun f => av N fun i => E i f)
  | vector {N m : ℕ} (h : 0 < N) {E : Tup m → Expect α} (d : ∀ i, Draw (E i)) :
      Draw (fun f => vecAv N fun i => E i f)

def flag (p : Prop) : ℝ := if p then 1 else 0
def UnitTest {α : Type} (f : α → ℝ) := ∀ i, |f i| ≤ 1
/-- Testing also against -f gives the two-sided bound. -/
def Close {α : Type} (E D : Expect α) (ε : ℝ) :=
  ∀ f, UnitTest f → E f ≤ D f + ε

def affine {m : ℕ} (u : Tup m) (Q : ℕ) (n : Tup m) : Tup m :=
  fun j => u j + (Q : ℤ) * n j

structure Test (k m : ℕ) where
  a : ℕ
  apos : 0 < a
  budget : a + m ≤ k
  c : ℕ
  cpos : 0 < c
  shift : Tup m
  P : ℤ → Tup m → ℂ
  real : ∀ t y, UnitReal (P t y)
  base : ∀ t, SlotPD (P t)
  axis : ∀ y, admissible (fun t => P t y)
  μ : Tup m → Law Tor
  spec : ∀ z, spectrum (μ z) (fun t => P t (affine shift c z))

structure Grid (k m H D : ℕ) where
  w : Tup m
  q : ℕ
  T : ℕ
  step : 0 < q
  len : 0 < T
  upper : (q^k * T)^10 ≤ H
  lower : H ≤ T^D

variable {k m H D : ℕ}
def Grid.atIndex (g : Grid k m H D) (n : Tup m) := affine g.w g.q n
def Grid.mean (g : Grid k m H D) (f : Tup m → ℝ) :=
  vecAv g.T fun n => f (g.atIndex n)

def heavy (μ : Law Tor) (H : ℕ) (τ : ℝ) (ξ : Tor) :=
  τ ≤ μ.mass (fun θ => ‖θ - ξ‖ ≤ 1 / (H : ℝ))

def Good {ι : Type} (F : ι → Test k m) (τ : ℝ) (g : Grid k m H D) (z : Tup m) :=
  ∀ j ξ, heavy ((F j).μ z) H τ ξ → ‖(g.q ^ (F j).a) • ξ‖ ≤ 1 / (g.T : ℝ)^2

structure Output {ι : Type} (F : ι → Test k m) (τ : ℝ) (H D : ℕ)
    (E : Expect (Grid k m H D)) : Prop where
  draw : Draw E
  marginal : Close (fun f => E fun g => g.mean f) (vecAv H) τ
  failure : E (fun g => g.mean fun z => flag (¬ Good F τ g z)) ≤ τ

def X (k s W : ℕ) := 2^(100*k^2) * (s*W)^10
def divisor (k m s W : ℕ) := X k s W ^ (2^(100*k^2) * (10^12)^m)

def Alignment (k m : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (s W H : ℕ) (F : ι → Test k m),
    2 ≤ k → m < k → 0 < s → Fintype.card ι ≤ s → 2^20 ≤ W →
    2^(divisor k m s W ^ 2) ≤ H →
    ∃ E, Output F (1 / W) H (divisor k m s W) E

/-- First two windows and the provisional horizontal centre are fixed.
Here m counts the remaining base slots. -/
structure Frame (m : ℕ) where
  d : ℤ
  Q : ℕ
  u : Tup m
  V : ℕ
  L : ℕ
  step : 0 < Q
  horiz : 0 < V
  vert : 0 < L

namespace Frame
variable (e : Frame m)
def x (i : ℤ) := e.d + (e.Q : ℤ) * i
def y (n : Tup m) := affine e.u e.Q n
def z (i : ℤ) (n : Tup m) := join (e.x i) (e.y n)
def before : Expect (Tup (m+1)) := fun f =>
  vecAv e.L fun n => av e.V fun i => f (e.z i n)

def see (F : Test k (m+1)) (δ : ℝ) (A : Set Vertex) (i : ℤ) (n : Tup m) :=
  δ ≤ (F.μ (e.z i n)).mass (fun ξ => (e.x i, ξ) ∈ A)

/-- Preimages of rounded pieces in the original frequency coordinates. -/
abbrev Pieces (ι : Type) (m : ℕ) := Tup m → ι → Finset (Set Vertex)

variable {ι : Type}
def Ready (F : ι → Test k (m+1)) (A : Pieces ι m) (H : ℕ) (τ δ : ℝ)
    (i : ℤ) (n : Tup m) : Prop :=
  ∀ j ξ, heavy ((F j).μ (e.z i n)) H τ ξ →
    ∃ B ∈ A (e.y n) j, e.see (F j) δ B i n ∧
      ∃ θ, ‖θ - ξ‖ ≤ 1 / (H : ℝ) ∧ (e.x i, θ) ∈ B ∧
        ∀ l ∈ box e.V, ∀ φ : Tor, (e.x l, φ) ∈ B →
          ‖(e.Q ^ (F j).a) • φ - (e.Q ^ (F j).a) • θ‖ ≤ 1 / (e.L : ℝ)

def Miss {J : ℕ} (F : ι → Test k (m+1)) (A : Pieces ι m) (δ : ℝ)
    (r : Tup J) (i : ℤ) (n : Tup m) :=
  ∃ j, ∃ B ∈ A (e.y n) j, e.see (F j) δ B i n ∧ ∀ t, ¬ e.see (F j) δ B (r t) n

/-- Numerical requirements only. No condition involving samples or the point. -/
structure Room (k H D D' : ℕ) (ε : ℝ) : Prop where
  upper : ∀ g : Grid k m e.L D', ((e.Q*g.q)^k * g.T.sqrt)^10 ≤ H
  lower : ∀ g : Grid k m e.L D', H ≤ g.T.sqrt^D
  radius : ∀ g : Grid k m e.L D', 1 / (g.T : ℝ)^2 +
    ((e.Q*g.q : ℕ) : ℝ)^k / H ≤ 1 / (g.T.sqrt : ℝ)^2
  cost : ∀ g : Grid k m e.L D', 2*(g.q : ℝ)*g.T.sqrt/e.V +
    2*m*(g.T.sqrt : ℝ)/g.T ≤ ε

def Third (F : ι → Test k (m+1)) (A : Pieces ι m) (H D J P : ℕ) (τ δ ε : ℝ) :=
  ∃ E : Expect (Grid k (m+1) H D), Draw E ∧
    Close (fun f => E fun g => g.mean f) e.before (2*ε) ∧
    E (fun g => g.mean fun z => flag (¬ Good F τ g z)) ≤
      (vecAv e.L fun n => av e.V fun i => flag (¬ e.Ready F A H τ δ i n)) +
        (P : ℝ)/(J+1) + 3*ε

end Frame
end Folk.Align
