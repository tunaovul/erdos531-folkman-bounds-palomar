module

public import Erdos531FolkmanBounds.Tower4.SelectFace

/-! REPORT7 §5.2 line 247. Lower-dimensional inputs. 'none' denotes
the offset test, with both distinguished weights assigned to u. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
namespace Face
variable {k n N : ℕ} (Z : Face k n)

def width : Option TestKind → ℕ
  | none => Z.wx + Z.wt
  | some i => i.weight Z.wx Z.wt

def fn (N : ℕ) : Option TestKind → Tup n → ℤ → ℂ
  | none, y => (Z.W y).C N 4 1
  | some i, y => i.eval (Z.W y) N

theorem fn_adm (hn : 0 < N) (i : Option TestKind) (y : Tup n) :
    admissible (Z.fn N i y) := by
  cases i with
  | none => exact (Z.W y).C_adm hn _ _
  | some i => exact i.adm _ hn

theorem fn_varies (hn : 0 < N) (i : Option TestKind) (u : ℤ) :
    SlotPD (fun y => Z.fn N i y u) := by
  intro y j
  cases i with
  | none => exact (Z.varies y j).C hn _ _ _
  | some i => exact i.varies (Z.varies y j) hn _

def derived (hn : 0 < N) (i : Option TestKind) : Input k (n+1) where
  arity := n+1
  pos := Nat.succ_pos _
  dim := le_rfl
  w := Fin.cons (Z.width i) Z.wy
  wpos j := by
    cases j using Fin.cases with
    | zero =>
      change 1 ≤ Z.width i
      cases i with
      | none => exact Z.px.trans (Nat.le_add_right _ _)
      | some i => cases i <;> first | exact Z.px | exact Z.pt
    | succ j => simpa using Z.py j
  budget := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have b := Z.budget
    cases i with
    | none => simp only [width]; omega
    | some i => cases i <;> simp only [width,TestKind.weight] <;> omega
  W x := Z.fn N i (fun j => x j.succ) (x 0)
  bounded x := (Z.fn_adm hn i _).bound _
  pd x j := by
    rw [← join_tail x]
    cases j using Fin.cases with
    | zero =>
      simp only [join_update_zero,join_zero,join_succ]
      exact Z.fn_adm hn _ _
    | succ j =>
      simp only [join_update_succ,join_zero,join_succ]
      exact Z.fn_varies hn _ _ _ _

theorem derived_grid (hn : 0 < N) (i : Option TestKind) (q : ℕ) (z : Tup (n+1)) :
    (Z.derived hn i).grid q z =
    Z.fn N i (stretch Z.wy q (fun j => z j.succ)) (↑(q^Z.width i : ℕ)*z 0) := by
  simp [Input.grid,derived]
  rfl

theorem offset (hn : 0 < N) (q : ℕ) {M : ℕ} (hm : 0 < M) :
    vecAv M (fun y => variance M (fun u =>
      (Z.W (stretch Z.wy q y)).C N 4 1 (↑(q^Z.wx*q^Z.wt:ℕ)*u))) ≤
    (Z.derived hn none).var q M := by
  let f (u : ℤ) (y : Tup n) :=
    (Z.W (stretch Z.wy q y)).C N 4 1 (↑(q^Z.wx*q^Z.wt:ℕ)*u)
  have eq : (Z.derived hn none).grid q =
      fun z : Tup (n+1) => f (z 0) (fun j => z j.succ) := by
    funext z
    refine (Z.derived_grid hn none q z).trans ?_
    simp only [width,fn,pow_add,f]
  change _ ≤ vecVar M (fun z : Tup (n+1) => (Z.derived hn none).grid q z)
  rw [eq]
  exact vec_conditional hm f

def frozen (i : TestKind) (j : Bool) (S N p : ℕ) :=
  vecAv N fun y => i.frozen j (Z.W (stretch Z.wy p y)) S N (p^Z.wx) (p^Z.wt)

theorem derived_var (hn : 0 < N) (i : TestKind) (M q : ℕ) :
    (Z.derived hn (some i)).var q M =
    Z.frozen i true N M q - (Z.frozen i false N M q)^2 := by
  let f (t : ℤ) (y : Tup n) :=
    i.eval (Z.W (stretch Z.wy q y)) N (↑(i.weight (q^Z.wx) (q^Z.wt):ℕ)*t)
  have w : q^Z.width (some i) = i.weight (q^Z.wx) (q^Z.wt) := by cases i <;> rfl
  have eq : (Z.derived hn (some i)).grid q =
      fun z : Tup (n+1) => f (z 0) (fun j => z j.succ) := by
    funext z
    refine (Z.derived_grid hn (some i) q z).trans ?_
    rw [w]
    rfl
  have co : (↑(Z.frozen i false N M q) : ℂ) = vecAv M (fun y => av M (fun t => f t y)) := by
    change (↑(vecAv M (fun y => av M (fun t => (f t y).re))) : ℂ) = _
    rw [vecAv,vecAv]
    simp only [smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,Complex.real_smul,
      av_real_coe, show ∀ t y, (↑(f t y).re : ℂ) = f t y from fun t y => (i.real _ _ _).2.2]
  change vecVar M (fun z : Tup (n+1) => (Z.derived hn (some i)).grid q z) = _
  rw [eq,vecVar,vec_join,vec_join,vec_swap,vec_swap]
  simp only [join_zero,join_succ]
  rw [← co,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

#print axioms derived_var
#print axioms offset
end Face
end Folk
