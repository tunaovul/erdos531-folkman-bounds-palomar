module

public import Erdos531FolkmanBounds.Tower4.TestChange

/-! Conditioning product averages, including the empty tuple. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

abbrev Tup (n : ℕ) := Fin n → ℤ
def join {n : ℕ} (t : ℤ) (x : Tup n) : Tup (n+1) := Fin.cons t x
@[simp] theorem join_zero {n : ℕ} (t : ℤ) (x : Tup n) : join t x 0 = t := rfl
@[simp] theorem join_succ {n : ℕ} (t : ℤ) (x : Tup n) (i : Fin n) :
    join t x i.succ = x i := by simp [join]
@[simp] theorem join_tail {n : ℕ} (x : Tup (n+1)) :
    join (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> simp

variable {n N : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
theorem vec_join (N : ℕ) (f : Tup (n+1) → V) :
    vecAv N f = av N (fun t => vecAv N (fun x => f (join t x))) := by
  let g (p : ℤ × Tup n) := join p.1 p.2
  have inj : Function.Injective g := by
    rintro ⟨t,x⟩ ⟨u,y⟩ h
    apply Prod.ext
    · exact congrFun h 0
    exact funext fun i => by simpa [g] using congrFun h i.succ
  have eq : xs N (n+1) = ((box N) ×ˢ xs N n).image g := by
    ext x
    simp only [xs,Fintype.mem_piFinset,mem_image,mem_product]
    constructor
    · intro m
      exact ⟨(x 0,fun i => x i.succ),⟨m _,fun i => m _⟩,join_tail x⟩
    rintro ⟨⟨t,y⟩,⟨m,l⟩,rfl⟩ i
    cases i using Fin.cases with
    | zero => exact m
    | succ i => simpa only [g,join_succ] using l i
  change (∑ x ∈ xs N (n+1), (∏ i, D N (x i)) • f x) = _
  rw [eq,sum_image inj.injOn,sum_product]
  simp only [av,vecAv,xs,smul_sum,g,Fin.prod_univ_succ,join_zero,join_succ,mul_smul]

theorem vec_swap (N M : ℕ) (f : ℤ → Tup n → V) :
    av M (fun t => vecAv N (f t)) = vecAv N (fun x => av M (fun t => f t x)) := by
  simp only [vecAv,av,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem vec_zero (N : ℕ) (f : Tup 0 → V) : vecAv N f = f (fun _ => 0) := by
  have eq : xs N 0 = {fun _ => 0} := by
    ext x
    rw [xs,Fintype.mem_piFinset,mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim _ _)
  change (∑ x ∈ xs N 0, (∏ i, D N (x i)) • f x) = _
  simp [eq]

theorem vec_const (n : ℕ) (hn : 0 < N) (a : V) : vecAv N (fun _ : Tup n => a) = a := by
  change (∑ x ∈ xs N n, xwt N x • a) = a
  rw [← sum_smul,sum_xwt hn,one_smul]

theorem vec_re (N : ℕ) (f : Tup n → ℂ) :
    vecAv N (fun x => (f x).re) = (vecAv N f).re := by
  simp only [vecAv,Complex.re_sum,Complex.smul_re]

theorem vec_add (N : ℕ) (f g : Tup n → V) :
    vecAv N (fun x => f x + g x) = vecAv N f + vecAv N g := by
  simp [vecAv,smul_add,sum_add_distrib]
theorem vec_sub (N : ℕ) (f g : Tup n → V) :
    vecAv N (fun x => f x - g x) = vecAv N f - vecAv N g := by
  simp [vecAv,smul_sub,sum_sub_distrib]

theorem vec_mono {f g : Tup n → ℝ} (h : ∀ x, f x ≤ g x) : vecAv N f ≤ vecAv N g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (prod_nonneg fun _ _ => D_nn _ _)

theorem vec_jensen (hn : 0 < N) (f : Tup n → ℂ) :
    ‖vecAv N f‖^2 ≤ vecAv N (fun x => ‖f x‖^2) := by
  induction n with
  | zero => rw [vec_zero,vec_zero]
  | succ n ih =>
    rw [vec_join,vec_join]
    apply (pow_le_pow_left₀ (norm_nonneg _) (av_norm _ _) 2).trans
    apply (mean_square hn _).trans
    exact av_mono fun _ _ => ih _

def vecVar (N : ℕ) (f : Tup n → ℂ) :=
  vecAv N (fun x => ‖f x‖^2) - ‖vecAv N f‖^2

theorem vec_conditional (hn : 0 < N) (f : ℤ → Tup n → ℂ) :
    vecAv N (fun x => variance N (fun t => f t x)) ≤
    vecVar N (fun y : Tup (n+1) => f (y 0) (fun i => y i.succ)) := by
  unfold vecVar variance
  rw [vec_join,vec_join,vec_swap,vec_swap,vec_sub]
  simp only [join_zero,join_succ]
  exact sub_le_sub_left (vec_jensen hn _) _

#print axioms vec_join
#print axioms vec_conditional
end Folk
