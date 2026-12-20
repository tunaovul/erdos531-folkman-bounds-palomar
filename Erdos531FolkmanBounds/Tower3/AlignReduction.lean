module

public import Erdos531FolkmanBounds.Tower3.AlignAllowances

/-! Reduction to the fixed-y graph construction, (6) through (9) of 531D. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m H s W : ℕ} {ι : Type}

/-- At fixed y for one function, cover all but 1/X of the energy and
supply the horizontal and vertical sum certificates on every piece. -/
structure Row (F : Test k (m+1)) (hh : 0 < H) (X₀ : ℕ) (y : Tup m) (A : Family) : Prop where
  size : A.card ≤ X₀^4
  residual : (av H fun i =>
    Align.residual (F.μ (join i y)) H (outside A i)) ≤ tol X₀
  cert : ∀ B ∈ A, Certified F hh (spread X₀) y B

def Rows (k m : ℕ) : Prop :=
  ∀ {s W H : ℕ} (a : Scale k m s W H) (F : Test k (m+1)) (y : Tup m),
    ∃ A, Row F a.big (X k s W) y A

def covered (F : ι → Test k (m+1)) (A : Frame.Pieces ι m) (H W X₀ : ℕ)
    (z : Tup (m+1)) :=
  ∀ j, hits ((F j).μ z) H (tol W) (tol (count X₀)) (A (fun i => z i.succ) j) (z 0)

theorem flag_all [Fintype ι] (p : ι → Prop) :
    flag (¬∀ j, p j) ≤ ∑ j, flag (¬p j) := by
  have nn (j : ι) (_ : j ∈ univ) : 0 ≤ flag (¬p j) := by unfold flag; split <;> simp
  by_cases h : ∀ j, p j
  · rw [flag,ite_eq_right (not_not.mpr h)]
    exact sum_nonneg nn
  rw [flag,ite_eq_left h]
  obtain ⟨j,hj⟩ := not_forall.mp h
  simpa [flag,hj] using (single_le_sum nn (mem_univ j))

local notation "x" => X k s W
local notation "b₀" => inner k m (X k s W)
variable {F : ι → Test k (m+1)} {A : Frame.Pieces ι m}

theorem row_coverage [Fintype ι] (a : Scale k m s W H) (size : Fintype.card ι ≤ s)
    (rows : ∀ y j, Row (F j) a.big x y (A y j)) :
    (vecAv H fun z => flag (¬covered F A H W x z)) ≤ tol W/2 := by
  rw [vec_join,vec_swap]
  apply le_trans _ (vec_const m a.big _).le
  apply vec_mono
  intro y
  let fail (j : ι) (i : ℤ) :=
    flag (¬hits ((F j).μ (join i y)) H (tol W) (tol (count x)) (A y j) i)
  have step (j : ι) : av H (fail j) ≤ 1000000*(W:ℝ)^2 * tol x := by
    apply (av_mono fun i _ => charge a.big a.wpos ((F j).μ (join i y)) (A y j) i
      (by unfold tol; positivity) (a.unseen (rows y j).size)).trans
    rw [av_left]
    exact mul_le_mul_of_nonneg_left (rows y j).residual (by positivity)
  apply le_trans (b := av H fun i => ∑ j, fail j i)
  · apply av_mono
    intro i _
    simp only [covered,join_succ,join_zero]
    exact flag_all _
  have eq : (av H fun i => ∑ j, fail j i) = ∑ j, av H (fail j) := by
    simp only [av,smul_sum]
    rw [sum_comm]
  rw [eq]
  apply (sum_le_sum (s := univ) fun j _ => step j).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast size : (Fintype.card ι : ℝ) ≤ s)
    (by unfold tol; positivity)).trans a.cover_budget

theorem sufficient (a : Scale k m s W H)
    (rows : ∀ y j, Row (F j) a.big x y (A y j)) :
    Pair.Sufficient F A (initial F a.big) (slopes (B := b₀) F a.big) (covered F A H W x)
      (tol W) (tol (count x)) (tol (precision x)) := by
  intro p d i n hi pre cv j ξ hξ
  let e := p.atD d
  have h := cv j
  simp only [Frame.z,join_zero,join_succ] at h
  obtain ⟨S,hS,seen,θ,hθ,hmem⟩ := h ξ hξ
  refine ⟨S,hS,seen,θ,hθ,hmem,?_⟩
  intro l hl φ hφ
  have cert := (rows (e.y n) j).cert S hS
  exact p.near (le_trans (by decide) a.hk) a.spread_pos a.spread_small
    (a.wide p.g) (a.first_long p.g) (a.second_long p) pre j d cert hi hl hmem hφ

theorem graph_of_rows (r : Rows k m) : GraphStep k m := by
  intro ι inst s W H F a size
  choose A hr using fun (y : Tup m) (j : ι) => r a (F j) y
  refine ⟨⟨A,initial F a.big,slopes F a.big,covered F A H W (X k s W),?_,
    row_coverage a size hr,sufficient a hr⟩⟩
  intro y
  apply (sum_le_sum (s := univ) fun j _ => (hr y j).size).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

theorem alignment_of_rows (base : Alignment k 0) (r : ∀ n, Rows k n) : Alignment k m :=
  induction base (fun n => graph_of_rows (r n))

#print axioms flag_all
#print axioms row_coverage
#print axioms sufficient
#print axioms graph_of_rows
#print axioms alignment_of_rows
end Folk.Align
