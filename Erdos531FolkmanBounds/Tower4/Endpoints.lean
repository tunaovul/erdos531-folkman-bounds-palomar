module

public import Erdos531FolkmanBounds.Tower4.FlatCube

/-! REPORT7 §6 lines 294–307. Each operation integrates one complete
pair of endpoints. Use sums for the restriction and divide afterwards. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

abbrev SeqR := ℕ → ℝ
def corners (f : SeqR) (a b : ℕ) : SeqR := fun j => f (a+j)*f (b+j)
def layer (M : ℕ) (B : SeqR → ℝ) (f : SeqR) :=
  ∑ a ∈ range M, ∑ b ∈ range M, B (corners f a b)

def boxSum (M : ℕ) : ℕ → SeqR → ℝ
  | 0 => fun f => f 0
  | n+1 => layer M (boxSum M n)
def boxMean (M n : ℕ) (f : SeqR) := boxSum M n f / (M:ℝ)^(2*n)

theorem corners_swap (f : SeqR) (a b c d : ℕ) :
    corners (corners f a b) c d = corners (corners f c d) a b := by
  funext x
  simp only [corners]
  rw [add_left_comm a c,add_left_comm b c,add_left_comm a d,add_left_comm b d]
  ring

theorem layer_comm (M N : ℕ) (B : SeqR → ℝ) :
    layer M (layer N B) = layer N (layer M B) := by
  funext f
  unfold layer
  calc
    _ = ∑ a ∈ range M, ∑ c ∈ range N, ∑ b ∈ range M, ∑ d ∈ range N,
        B (corners (corners f a b) c d) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      conv => rhs; rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => congrArg B (corners_swap _ _ _ _ _)

theorem layer_mono {M N : ℕ} (le : M ≤ N) {B : SeqR → ℝ} (nn : ∀ f, 0 ≤ B f) (f : SeqR) :
    layer M B f ≤ layer N B f := by
  have m := range_mono le
  unfold layer
  apply le_trans (sum_le_sum (s := range M) (fun a _ =>
    sum_le_sum_of_subset_of_nonneg (f := fun b => B (corners f a b)) m (fun _ _ _ => nn _)))
  exact sum_le_sum_of_subset_of_nonneg m fun _ _ _ => sum_nonneg fun _ _ => nn _

theorem layer_le (M : ℕ) {B C : SeqR → ℝ} (h : ∀ f, B f ≤ C f) (f : SeqR) :
    layer M B f ≤ layer M C f :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

theorem boxSum_one (M : ℕ) (f : SeqR) : boxSum M 1 f = (∑ i ∈ range M, f i)^2 := by
  simp only [boxSum,layer,corners,add_zero,sq,mul_sum,sum_mul]
  exact sum_comm

theorem boxSum_nn (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (f : SeqR) : 0 ≤ boxSum M n f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      rw [boxSum_one]
      exact sq_nonneg _
    rw [boxSum,layer]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ih (by omega) _

theorem boxSum_mono {M N n : ℕ} (le : M ≤ N) (hn : 2 ≤ n) (f : SeqR) :
    boxSum M n f ≤ boxSum N n f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [boxSum,boxSum]
    apply (layer_mono le (boxSum_nn M (by omega : 1 ≤ n)) f).trans
    by_cases h : 2 ≤ n
    · exact layer_le N (ih h) f
    have z : n = 1 := by omega
    subst n
    change layer N (layer M (boxSum M 0)) f ≤ layer N (boxSum N 1) f
    rw [layer_comm]
    exact layer_mono le (boxSum_nn N (n := 1) le_rfl) f

theorem boxMean_one (M : ℕ) (f : SeqR) : boxMean M 1 f = (avg (range M) f)^2 := by
  rw [boxMean,boxSum_one,avg,card_range,div_pow,mul_one]

theorem boxMean_zero (M : ℕ) (f : SeqR) : boxMean M 0 f = f 0 := by
  simp [boxMean,boxSum]

theorem boxMean_succ (M n : ℕ) (f : SeqR) :
    boxMean M (n+1) f =
    avg (range M) (fun a => avg (range M) (fun b => boxMean M n (corners f a b))) := by
  simp only [boxMean,boxSum,layer,avg,card_range,← sum_div,mul_add,mul_one,pow_add,
    div_mul_eq_div_div,sq]

theorem boxMean_nn (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (f : SeqR) :
    0 ≤ boxMean M n f := div_nonneg (boxSum_nn M hn f) (by positivity)

theorem boxMean_mono {M P n : ℕ} (hm : 0 < M) (le : M ≤ P) (hn : 2 ≤ n) (f : SeqR) :
    boxMean M n f ≤ ((P:ℝ)/M)^(2*n) * boxMean P n f := by
  have hp := hm.trans_le le
  rw [boxMean,boxMean,div_pow,div_mul_div_comm,mul_comm ((M:ℝ)^(2*n)),
    mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (boxSum_mono le hn _) (by positivity)
#print axioms boxMean_mono
end Folk
