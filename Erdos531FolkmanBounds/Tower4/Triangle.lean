module

public import Erdos531FolkmanBounds.Tower4.Three

/-! The triangular probability law of REPORT7 §2, and row domination. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem D_nn (N : ℕ) (x : ℤ) : 0 ≤ D N x :=
  div_nonneg (le_max_left _ _) (sq_nonneg _)

theorem D_le {N : ℕ} (hn : 0 < N) (x : ℤ) : D N x ≤ 1/N := by
  have p : (0:ℝ) < N := by exact_mod_cast hn
  rw [D, div_le_div_iff₀ (by positivity) p, one_mul,sq]
  exact mul_le_mul_of_nonneg_right (max_le p.le (sub_le_self _ (abs_nonneg _))) p.le

theorem D_inside {N : ℕ} {x : ℤ} (hx : x ∈ box N) :
    D N x = ((N:ℝ) - |(x:ℝ)|) / (N:ℝ)^2 := by
  rw [D, max_eq_right]
  rw [sub_nonneg, abs_le]
  rw [box,mem_Icc] at hx
  exact_mod_cast hx

theorem sum_box_abs (N : ℕ) : ∑ x ∈ box N, |(x:ℝ)| = (N:ℝ)*(N+1) := by
  induction N with
  | zero => simp [box]
  | succ N ih =>
    have eq : box (N+1) = insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (box N)) := by
      ext i
      simp only [box,mem_insert,mem_Icc]
      omega
    have a : -((N:ℤ)+1) ∉ insert ((N:ℤ)+1) (box N) := by
      simp only [box,mem_insert,mem_Icc]; omega
    have b : (N:ℤ)+1 ∉ box N := by rw [box,mem_Icc]; omega
    rw [eq,sum_insert a,sum_insert b,ih,Int.cast_neg,abs_neg,Int.cast_add,
      Int.cast_one,Int.cast_natCast,abs_of_nonneg (by positivity),Nat.cast_succ]
    ring

theorem D_total {N : ℕ} (hn : 0 < N) : ∑ x ∈ box N, D N x = 1 := by
  have p : (0:ℝ) < N := by exact_mod_cast hn
  rw [sum_congr rfl (fun _ hx => D_inside hx),← sum_div,sum_sub_distrib,
    sum_const,nsmul_eq_mul,box_card,sum_box_abs,div_eq_iff (by positivity)]
  push_cast
  ring

@[simp] theorem phase_norm (x : Tor) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem Plane.B_le (W : Plane) {N : ℕ} (hn : 0 < N) (z : Vertex) : W.B N z ≤ 1 := by
  unfold Plane.B av
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  apply le_trans _ (D_total hn).le
  apply sum_le_sum
  intro t _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (D_nn _ _),norm_mul,phase_norm,mul_one]
  exact mul_le_of_le_one_right (D_nn _ _) (W.bounded _ _)

theorem Restricted.dom {W : Plane} {N : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N)
    (p : Vertex → Prop) :
    P.mass p ≤ av (shrink N r 1000) (fun x => (W.μ x).mass (fun y => p (x,y))) := by
  obtain ⟨v,hv,-⟩ := res.anchor
  apply (hv p).trans
  apply sum_le_sum
  intro x _
  rw [smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (D_nn _ _)
  apply sum_le_sum
  intro y hy
  by_cases m : p (x,y)
  · simp only [ite_eq_left m]
    exact mul_le_of_le_one_right ((W.μ x).nn y hy) (W.B_le hn _)
  simp only [ite_eq_right m,le_refl]

theorem Restricted.outside {W : Plane} {N : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) {L : ℕ} (eq : shrink N r 1000 = L)
    (hl : 0 < L) {E : Finset ℤ} (few : (E.card:ℝ) ≤ 2*r^60*L) :
    P.mass (fun z => z.1 ∉ box L \ E) ≤ 2*r^60 := by
  have pos : (0:ℝ) < L := by exact_mod_cast hl
  apply (res.dom hn _).trans
  rw [eq,av]
  calc
    _ ≤ ∑ x ∈ box L, if x ∈ E then (1:ℝ)/L else 0 := by
      apply sum_le_sum
      intro x hx
      by_cases m : x ∈ E
      · simp [Law.mass,hx,m]
        exact (mul_le_of_le_one_right (D_nn L x) (W.μ x).total).trans (by simpa using D_le hl x)
      simp [Law.mass,hx,m]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ pos]
      apply le_trans _ few
      exact_mod_cast card_le_card (show (box L).filter (· ∈ E) ⊆ E from
        fun _ m => (mem_filter.mp m).2)
#print axioms Restricted.outside
end Folk
