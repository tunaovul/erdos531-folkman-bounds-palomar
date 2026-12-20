module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field

/-! The interfaces follow REPORT7, §§2–7. All averages have finite support. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk
abbrev Tor := AddCircle (1 : ℝ)
def phase (a : Tor) : ℂ := a.toCircle
def box (N : ℕ) := Icc (-(N : ℤ)) (N : ℤ)
def D (N : ℕ) (x : ℤ) : ℝ := max 0 ((N : ℝ) - |(x : ℝ)|) / (N : ℝ)^2

def av {V : Type} [AddCommMonoid V] [SMul ℝ V] (N : ℕ) (f : ℤ → V) : V :=
  ∑ x ∈ box N, D N x • f x

def vecAv {d : ℕ} {V : Type} [AddCommMonoid V] [SMul ℝ V]
    (N : ℕ) (f : (Fin d → ℤ) → V) : V :=
  ∑ x ∈ Fintype.piFinset (fun _ => box N), (∏ i, D N (x i)) • f x

def variance (N : ℕ) (f : ℤ → ℂ) : ℝ :=
  av N (fun x => ‖f x‖^2) - ‖av N f‖^2

structure Law (α : Type) where
  supp : Finset α
  wt : α → ℝ
  nn : ∀ x ∈ supp, 0 ≤ wt x
  total : ∑ x ∈ supp, wt x ≤ 1

def Law.mass {α : Type} (μ : Law α) (p : α → Prop) : ℝ :=
  ∑ x ∈ μ.supp, if p x then μ.wt x else 0

def spectrum (μ : Law Tor) (f : ℤ → ℂ) : Prop :=
  ∀ x, f x = ∑ a ∈ μ.supp, μ.wt a • phase (x • a)

def admissible (f : ℤ → ℂ) : Prop :=
  (∃ p : ℕ, 0 < p ∧ Function.Periodic f (p : ℤ)) ∧ ∃ μ, spectrum μ f

structure Input (k d : ℕ) where
  arity : ℕ
  pos : 1 ≤ arity
  dim : arity ≤ d
  w : Fin arity → ℕ
  wpos : ∀ i, 1 ≤ w i
  budget : ∑ i, w i ≤ k
  W : (Fin arity → ℤ) → ℂ
  bounded : ∀ x, ‖W x‖ ≤ 1
  pd : ∀ x i, admissible (fun t => W (Function.update x i t))

def Input.grid {k d : ℕ} (F : Input k d) (q : ℕ) (x : Fin F.arity → ℤ) :=
  F.W (fun i => (q : ℤ)^F.w i * x i)

def Input.var {k d : ℕ} (F : Input k d) (q M : ℕ) :=
  vecAv M (fun x => ‖F.grid q x‖^2) - ‖vecAv M (F.grid q)‖^2

def cost (k d b : ℕ) (η : ℝ) : ℝ :=
  (2:ℝ)^(((2:ℝ)^(100*k^2) * b / η)^((10^12:ℕ)^(d+1)))

def Flat (k d : ℕ) : Prop :=
  ∀ (b N : ℕ) (η : ℝ) (F : Fin b → Input k d),
    1 ≤ b → 0 < η → η ≤ 1 / 2^20 →
    cost k d b η ^ 2 ≤ Real.logb 2 N →
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧
      (N : ℝ) ≤ (M : ℝ) ^ cost k d b η ∧
      (q : ℝ)^k * M ≤ η * N ∧ ∀ i, (F i).var q M ≤ η

def Lemma1 : Prop := ∀ k d, 2 ≤ k → 1 ≤ d → d ≤ k → Flat k d

/-! §§3–4 -/
structure Plane where
  W : ℤ → ℤ → ℂ
  μ : ℤ → Law Tor
  rows : ∀ x, spectrum (μ x) (W x)
  rowPeriod : ∀ x, ∃ p : ℕ, 0 < p ∧ Function.Periodic (W x) (p : ℤ)
  cols : ∀ t, admissible (fun x => W x t)
  bounded : ∀ x t, ‖W x t‖ ≤ 1

def Plane.mean (W : Plane) (Q P L T : ℕ) : ℝ :=
  (av L (fun x => av T (fun t => W.W (Q*x) (P*t)))).re
def Plane.J (W : Plane) (N : ℕ) (x : ℤ) := av N (W.W x)
def Plane.H (W : Plane) (N : ℕ) (t : ℤ) := av N fun x => W.W x t
def Plane.R (W : Plane) (N : ℕ) (x : ℤ) := av N fun t => ‖W.W x t‖^2

-- m counts all factors. Its final sign is negative for m ∈ {3,4,6}.
def sign (m i : ℕ) : ℤ := if i < (m+1)/2 then 1 else -1
def Plane.C (W : Plane) (N m : ℕ) (b t : ℤ) : ℂ :=
  vecAv N fun x : Fin (m-1) → ℤ =>
    (∏ i, W.W (x i) (sign m i * t)) *
    W.W ((∑ i : Fin (m-1), sign m i * x i) - b) (-t)

def shrink (N : ℕ) (r : ℝ) (a : ℕ) := ⌊r^a * N⌋₊
def lengths (N : ℕ) (r : ℝ) : Finset ℕ :=
  {N, shrink N r 1000, shrink N r 20000, shrink N r 40000}

structure Tests (W : Plane) (N : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1 / 2^30
  large : r⁻¹^(10^8:ℕ) ≤ N
  flatJ : variance N (W.J N) ≤ r^(10^6:ℕ)
  flatH : variance N (W.H N) ≤ r^(10^6:ℕ)
  flatR : variance N (fun x => W.R N x) ≤ r^(10^6:ℕ)
  flatC : ∀ m ∈ ({3,4,6} : Finset ℕ), variance N (W.C N m 0) ≤ r^(10^6:ℕ)
  gap : 10*r ≤ av N (fun x => W.R N x - ‖W.J N x‖^2)
  stable : ∀ L ∈ lengths N r, ∀ T ∈ lengths N r,
    W.mean 1 1 L T ≤ W.mean 1 1 N N + r^500

def Slope (W : Plane) (N : ℕ) (r : ℝ) (a : Tor) : Prop :=
  (∃ μ, spectrum μ (W.C N 4 1) ∧
    r^5000 ≤ μ.mass (fun ξ => ‖ξ - a‖ ≤ r⁻¹^10000 / N)) ∧
  r^100 ≤ av (shrink N r 1000) (fun x => (W.μ x).mass (fun ξ =>
    ‖ξ - x • a‖ ≤ r⁻¹^10000 / N ∧ r⁻¹^30000 / N ≤ ‖ξ‖))

def Section3 : Prop := ∀ W N r, Tests W N r → ∃ a, Slope W N r a

def mLen (M : ℕ) := ⌊(M:ℝ)^((1:ℝ)/10)⌋₊
def StepFits (Q P M N : ℕ) (r : ℝ) : Prop :=
  0 < Q ∧ 0 < P ∧ ((max Q P : ℕ) : ℝ) * M ≤ r^(10^7:ℕ)*N ∧
    r⁻¹^(10^8:ℕ) ≤ M
def Gain (W : Plane) (N Q P M : ℕ) (r : ℝ) : Prop :=
  let m' := shrink (mLen M) r 1000
  ∃ l : ℕ, 1 ≤ l ∧ (l:ℝ) ≤ r⁻¹^300 ∧
    W.mean 1 1 N N + r^260 ≤ W.mean (l*Q) P m' m'

def Section4 : Prop := ∀ W N r a Q P M, Tests W N r → Slope W N r a →
  StepFits Q P M N r → ‖(Q*P) • a‖ ≤ (Real.sqrt M)⁻¹ → Gain W N Q P M r

def ForceSlope : Prop := ∀ W N r a (Q P M : ℕ), Tests W N r → Slope W N r a →
  StepFits Q P M N r → ((Q*P : ℕ):ℝ)*M ≤ r^(2*10^8:ℕ)*N →
  variance M (fun u => W.C N 4 1 ((Q*P:ℕ)*u)) ≤ r^30000 →
  ‖(Q*P) • a‖ ≤ (Real.sqrt M)⁻¹

abbrev Vertex := ℤ × Tor
def Plane.B (W : Plane) (N : ℕ) (z : Vertex) : ℝ :=
  (av N (fun t => W.W z.1 t * phase (-(t • z.2)))).re
def signedSum {m : ℕ} (z : Fin m → Vertex) :=
  ∑ i : Fin m, sign m i • z i
def row (P : Law Vertex) (x : ℤ) := P.mass fun z => z.1 = x
def pairMass (P : Law Vertex) (L : ℕ) (h : ℤ) :=
  (L:ℝ) * ∑ z ∈ P.supp, P.wt z * row P (z.1 - h)

structure Restricted (W : Plane) (N : ℕ) (r : ℝ) (P : Law Vertex) : Prop where
  high : r^2/2 ≤ P.mass (fun z => r⁻¹^30000/N ≤ ‖z.2‖)
  anchor : ∃ v : Vertex,
    (∀ p : Vertex → Prop, P.mass p ≤
      av (shrink N r 1000) (fun x => ∑ a ∈ (W.μ x).supp,
        if p (x,a) then (W.μ x).wt a * W.B N ((x,a) - v) else 0)) ∧
    av (shrink N r 1000) (fun x => ∑ a ∈ (W.μ x).supp,
      (W.μ x).wt a * W.B N ((x,a) - v)) ≤ P.mass (fun _ => True) + r^160
  cover : ∀ m ∈ ({3,4,6} : Finset ℕ), ∃ A : Finset Tor, (A.card:ℝ) ≤ r⁻¹^6600 ∧
    ∀ z : Fin m → Vertex, (∀ i, z i ∈ P.supp) → (signedSum z).1 = 0 →
      ∃ a ∈ A, ‖(signedSum z).2 - a‖ ≤ 6 / (N:ℝ)

structure Projected (N L : ℕ) (r : ℝ) (P : Law Vertex) : Prop where
  vertical : ∀ m ∈ ({3,4,6} : Finset ℕ),
    (L:ℝ) * (∑ z ∈ Fintype.piFinset (fun _ : Fin m => P.supp),
      if (signedSum z).1 = 0 ∧ r⁻¹^8100/N < ‖(signedSum z).2‖
        then ∏ i, P.wt (z i) else 0) ≤ r^200
  horizontal : ∀ a : Tor, ‖∑ x ∈ box L,
    (row P x - P.mass (fun _ => True) * D L x) • phase (x • a)‖ ≤ r^150
  pairs : (((box (19*L/10)).filter (fun h => pairMass P L h < r^6)).card:ℝ) ≤ r^100*L

def RestrictGraph : Prop := ∀ W N r, Tests W N r → ∃ P, Restricted W N r P
def ProjectGraph : Prop := ∀ W N r P, Tests W N r → Restricted W N r P →
  Projected N (shrink N r 1000) r P
def Straighten : Prop := ∀ W N r P, Tests W N r → Restricted W N r P →
  Projected N (shrink N r 1000) r P → ∃ a, Slope W N r a

/-! §5. The one-variable and inductive steps of the iteration. -/
def Recurrence : Prop :=
  ∀ (k w X : ℕ) (θ : Tor), 2 ≤ k → 1 ≤ w → w ≤ k → 2^(2^(100*k^2)) ≤ X →
    ∃ n ∈ Icc 1 X, ‖(n^w) • θ‖ ≤ (X:ℝ)^(-(1 / 2^(20*k^2) : ℝ))

def SliceGain : Prop := ∀ W N r (Q P M : ℕ), Tests W N r → StepFits Q P M N r →
  ((Q*P : ℕ):ℝ)*M ≤ r^(2*10^8:ℕ)*N →
  variance M (fun u => W.C N 4 1 ((Q*P:ℕ)*u)) ≤ r^30000 →
  Gain W N Q P M r

def BaseFlat : Prop := ∀ k, 2 ≤ k → Flat k 1
def HigherFlat : Prop := ∀ k d, 2 ≤ k → 1 ≤ d → d+1 ≤ k → Flat k d → Flat k (d+1)
def roundR (k b : ℕ) (η : ℝ) := (η / (2^(50*k^2)*(b:ℝ)))^10
def rounds (k b : ℕ) (η : ℝ) :=
  ⌈300*(b:ℝ)*k^2 / (roundR k b η)^(10^7:ℕ)⌉₊
def exponentA (k d b : ℕ) (η : ℝ) :=
  ((2:ℝ)^(100*k^2)*b/η)^((10^12:ℕ)^(d+1))
def LengthCheck : Prop := ∀ (k d b : ℕ) (η : ℝ),
  2 ≤ k → 1 ≤ d → d ≤ k → 1 ≤ b → 0 < η → η ≤ 1/2^20 →
  let A := exponentA k d b η
  let a := A^((1:ℝ)/10)
  exponentA k (d-1) (100*b*k^2) ((roundR k b η)^(2*10^8:ℕ)) ≤ a ∧
    3 + (rounds k b η : ℝ)*(100*k^2+2*a) < A/2

/-! §6. Reciprocals of u_i are integers. -/
def invU (k : ℕ) : ℕ → ℕ
  | 0 => 2^(2^(10*k))
  | i+1 => invU k i ^ 2 * (100*k)^(10*k)
def u (k i : ℕ) := ((invU k i : ℕ) : ℝ)⁻¹
def bigB (k : ℕ) := (2:ℕ)^(2^(2^(200*k)))
def cyclic (P : ℕ) (f : ℕ → ℝ) (x : ℕ) := f (x % P)
def cube (j P : ℕ) (f : ℕ → ℝ) (h : Fin j → ℕ) : ℝ :=
  (∑ z ∈ range P, ∏ S : Finset (Fin j), cyclic P f (z + ∑ i ∈ S, h i)) / P
def U (j P : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ h ∈ Fintype.piFinset (fun _ : Fin j => range P), cube j P f h) / (P:ℝ)^j
def AP (A : Finset ℕ) : Prop :=
  ∃ a d l : ℕ, 0 < d ∧ 0 < l ∧ A = (range l).image (fun i => a + d*i)
def PartitionBias (k H : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ parts : Finset (Finset ℕ), (∀ A ∈ parts, AP A) ∧
    (parts.biUnion id = Icc 1 H) ∧ (parts : Set (Finset ℕ)).PairwiseDisjoint id ∧
    (H:ℝ)*u k k ≤ ∑ A ∈ parts, (if H ≤ A.card ^ bigB k then |∑ x ∈ A, f x| else 0) ∧
    (∑ A ∈ parts, if A.card ^ bigB k < H then (A.card:ℝ) else 0) ≤ (H:ℝ)*u k k^3
def LocalInverse : Prop := ∀ (k H : ℕ) (f : ℕ → ℝ), 2 ≤ k → 2^bigB k ≤ H →
  (∀ x, |f x| ≤ 1) → (∀ x, x ∉ Icc 1 H → f x = 0) →
  u k 0 ≤ U k (8*k*H) f → PartitionBias k H f

/-! §7 -/
def FS (k n : ℕ) (χ : ℕ → Bool) : Prop :=
  ∃ a : Fin k → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i ≤ n ∧
    ∃ c, ∀ T : Finset (Fin k), T.Nonempty → χ (∑ i ∈ T, a i) = c

def invP (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | m+2 => 2 * invP k (m+1) * (10*k^4)^(2^(m+1))
def E (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => bigB k ^ 10
  | m+2 => (E k (m+1) * bigB k ^ 10)^(10 * invU k k ^ 10)

structure Prog where
  start : ℕ
  step : ℕ
  len : ℕ
  hs : 0 < start
  hd : 0 < step
  hl : 0 < len
def Prog.atIndex (P : Prog) (x : ℕ) := P.start + P.step * x
def Prog.vol (P : Prog) := P.step * P.len
def successes {m : ℕ} (P : Fin m → Prog) (n : ℕ) (χ : ℕ → Bool) (c : Bool) :=
  (Fintype.piFinset (fun i => range (P i).len)).filter fun x =>
    ∀ T : Finset (Fin m), T.Nonempty →
      let y := ∑ i ∈ T, (P i).atIndex (x i)
      y ≤ n ∧ χ y = c
def Counting : Prop := ∀ (k m n : ℕ) (χ : ℕ → Bool), 2 ≤ k → 1 ≤ m → m ≤ k →
  ¬FS k n χ → 2^(E k m ^ 2) ≤ n →
  ∃ (P : Fin m → Prog) (c : Bool),
    (∀ i x, x < (P i).len → (P i).atIndex x ≤ n) ∧
    (∀ i j, i.val+1 = j.val → (P j).step ∣ (P i).step ∧
      invU k k ^ 100 * (P i).vol ≤ (P j).vol) ∧
    (∀ i, n ≤ (P i).len ^ E k m) ∧
    (∏ i, (P i).len) ≤ invP k m * (successes P n χ c).card
def Section7 : Prop := ∀ (k n : ℕ) (χ : ℕ → Bool), 2 ≤ k → 2^(E k k ^ 2) ≤ n → FS k n χ
def TowerBound : Prop := ∀ k : ℕ, 2 ≤ k →
  2^(E k k ^ 2) ≤ (fun y : ℕ => 2 ^ y)^[4] (300*k)
end Folk
