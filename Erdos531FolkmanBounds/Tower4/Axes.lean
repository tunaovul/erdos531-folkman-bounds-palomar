module

public import Erdos531FolkmanBounds.Tower4.Compare

/-! REPORT7 §4 lines 187–192, 213–217. Modulated averages and swaps. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def slice (W : Plane) (T P : ℕ) (x : ℤ) (b : Tor) :=
  (W.μ x).ev (fun y => K T (P • (y-b)))
def corr (W : Plane) (Q P L T : ℕ) (a : Tor) :=
  av L (fun x => slice W T P (Q*x) ((Q*x:ℤ) • a))
def base (L T : ℕ) (a : Tor) := av L (fun x => K T (x • a))

theorem av_swap {V : Type} [AddCommGroup V] [Module ℝ V] (L T : ℕ) (f : ℤ → ℤ → V) :
    av L (fun x => av T (f x)) = av T (fun t => av L (fun x => f x t)) := by
  simp only [av,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem slice_eq (W : Plane) (T P : ℕ) (x : ℤ) (b : Tor) :
    (slice W T P x b : ℂ) = av T (fun t => W.W x (P*t) * phase (-((P*t:ℤ) • b))) := by
  have row (t) : W.W x t = ∑ y ∈ (W.μ x).supp, (W.μ x).wt y • phase (t • y) := W.rows x t
  unfold av slice Law.ev
  simp only [row,sum_mul,smul_sum,smul_mul_assoc,← phase_add,← sub_eq_add_neg,
    ← smul_sub,Complex.ofReal_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [Complex.ofReal_mul,← Complex.real_smul,← transform,av,smul_sum]
  apply sum_congr rfl
  intro t _
  rw [smul_comm (D T t),mul_comm (P:ℤ),mul_smul,natCast_zsmul]

theorem corr_swap (W : Plane) (Q P L T : ℕ) (a : Tor) :
    corr W Q P L T a = corr W.dual P Q T L a := by
  have h (V : Plane) (q p l t : ℕ) : corr V q p l t a =
      (av l (fun x => av t (fun j => V.W (q*x) (p*j) *
        phase (-((p*j:ℤ) • ((q*x:ℤ) • a)))))).re := by
    rw [← av_re]
    unfold corr
    simp only [← slice_eq,Complex.ofReal_re]
  rw [h,h,av_swap]
  simp only [Plane.dual,← mul_smul]
  congr 1
  apply sum_congr rfl
  intro t _
  dsimp only
  congr 1
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [mul_comm ((P:ℤ)*t) ((Q:ℤ)*x)]

theorem corr_zero (W : Plane) (Q P L T : ℕ) : corr W Q P L T 0 = W.mean Q P L T := by
  unfold corr Plane.mean
  rw [← av_re]
  apply sum_congr rfl
  intro x _
  have t := congrArg Complex.re (slice_eq W T P (Q*x) 0)
  simp only [smul_zero,neg_zero,phase_zero,mul_one,Complex.ofReal_re] at t ⊢
  rw [t]

theorem mean_swap (W : Plane) (Q P L T : ℕ) :
    W.mean Q P L T = W.dual.mean P Q T L := by rw [← corr_zero,corr_swap,corr_zero]
theorem base_swap (L T : ℕ) (a : Tor) : base L T a = base T L a := by
  have h (l t : ℕ) : base l t a = (av l (fun x => av t (fun y => phase (y • x • a)))).re := by
    rw [← av_re]
    simp only [base,transform,Complex.ofReal_re]
  rw [h,h,av_swap]
  simp only [← mul_smul]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only
  congr 1
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [mul_comm i j]

theorem slice_zero (W : Plane) (T : ℕ) (x : ℤ) : slice W T 1 x 0 = (W.J T x).re := by
  simp [slice,W.J_re]
theorem slice_pos (W : Plane) (T P : ℕ) (x : ℤ) (a : Tor) : 0 ≤ slice W T P x a :=
  Law.ev_nn _ fun _ _ => K_nn _ _
theorem slice_le (W : Plane) (T P : ℕ) (x : ℤ) (a : Tor) : slice W T P x a ≤ 1 :=
  (W.μ x).sum_le zero_le_one fun _ _ => K_le _ _

def loss (W : Plane) (T : ℕ) (x : ℤ) := (W.μ x).ev (penalty T)
theorem loss_nn (W : Plane) (T : ℕ) (x : ℤ) : 0 ≤ loss W T x :=
  Law.ev_nn _ fun _ _ => penalty_nn _ _

theorem slice_compare (W : Plane) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {U M p : ℕ} (hu : 0 < U) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000 * U)
    (x : ℤ) (b : Tor) :
    slice W U 1 x b ≤ slice W M p x b + r^490 := by
  unfold slice
  apply le_trans _ (add_le_add le_rfl ((W.μ x).ev_const (by positivity : 0 ≤ r^490)))
  rw [← Law.ev_add]
  apply Law.ev_mono
  intro y _
  rw [one_smul]
  exact (le_add_of_nonneg_right (penalty_nn _ _)).trans (kernel_compare hr sm hu hm fit _)

theorem loss_bound (W : Plane) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {U M : ℕ} (hu : 0 < U) (hm : 0 < M) (fit : (M:ℝ) ≤ r^1000 * U) (x : ℤ) :
    (W.J U x).re + loss W U x ≤ (W.J M x).re + r^490 := by
  rw [W.J_re,W.J_re,loss,← Law.ev_add]
  apply le_trans _ (add_le_add le_rfl ((W.μ x).ev_const (by positivity : 0 ≤ r^490)))
  rw [← Law.ev_add]
  apply Law.ev_mono
  intro y _
  simpa only [one_smul] using kernel_compare hr sm hu hm
    (p := 1) (by simpa using fit) y

theorem corr_down (W : Plane) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {U M p : ℕ} (hu : 0 < U) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000 * U)
    {L : ℕ} (hl : 0 < L) (Q : ℕ) (a : Tor) :
    corr W Q 1 L U a ≤ corr W Q p L M a + r^490 := by
  unfold corr
  rw [← av_const hl (r^490),← av_add]
  exact av_mono fun _ _ => slice_compare W hr sm hu hm fit _ _

theorem corr_right (W : Plane) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {U M p : ℕ} (hu : 0 < U) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000 * U)
    {L : ℕ} (hl : 0 < L) (Q : ℕ) (a : Tor) :
    corr W 1 Q U L a ≤ corr W p Q M L a + r^490 := by
  rw [corr_swap,corr_swap W p]
  exact corr_down _ hr sm hu hm fit hl _ _
#print axioms corr_right
end Folk
