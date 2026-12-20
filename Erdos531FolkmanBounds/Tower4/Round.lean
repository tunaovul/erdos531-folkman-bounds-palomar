module

public import Erdos531FolkmanBounds.Tower4.Paths

/-! REPORT7 §3.1 line 121. Work inside the N-torsion of Tor.
Nearest grid rounding gives an error of at most half a grid step. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

def gridPt (N : ℕ) (j : ℤ) : Tor := ((j:ℝ)/N : ℝ)
def rounded (N : ℕ) (a : Tor) := gridPt N (round ((N:ℝ) * (shortLift a).choose))
def snap (N : ℕ) (z : Vertex) : Vertex := (z.1,rounded N z.2)

theorem grid_period {N : ℕ} (hn : 0 < N) (j : ℤ) : (N:ℤ) • gridPt N j = 0 := by
  have p : (0:ℝ) < N := by exact_mod_cast hn
  rw [gridPt,← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast,mul_div_cancel₀ _ p.ne']
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨j,by simp [zsmul_eq_mul]⟩

theorem rounded_dist {N : ℕ} (hn : 0 < N) (a : Tor) : N*‖a-rounded N a‖ ≤ 1/2 := by
  let x := (shortLift a).choose
  let j := round ((N:ℝ)*x)
  have hx : (x : Tor) = a := (shortLift a).choose_spec.1
  have p : (0:ℝ) < N := by exact_mod_cast hn
  have q : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h : (N:ℝ)*|x-(j:ℝ)/N| ≤ 1/2 := by
    rw [← abs_of_pos p,← abs_mul,mul_sub,abs_of_pos p,mul_div_cancel₀ _ p.ne']
    exact abs_sub_round _
  have h' : |x-(j:ℝ)/N| ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_right q (abs_nonneg (x-(j:ℝ)/N))]
  change N * ‖a-gridPt N j‖ ≤ _
  rw [← hx,gridPt,← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; exact h')]
  exact h

theorem grid_index {N : ℕ} (hn : 0 < N) (a : Tor) (ha : (N:ℤ) • a = 0) :
    ∃ j ∈ box N, gridPt N j = a ∧ |(j:ℝ)| = N*‖a‖ := by
  obtain ⟨x,hx,nx⟩ := shortLift a
  rw [← hx,← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast] at ha
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp ha
  rw [zsmul_eq_mul,mul_one] at hj
  have p : (0:ℝ) < N := by exact_mod_cast hn
  have eq : |(j:ℝ)| = N*‖a‖ := by rw [hj,abs_mul,abs_of_pos p,nx]
  refine ⟨j,?_,?_,eq⟩
  · have h : |(j:ℝ)| ≤ N := by
      have t := AddCircle.norm_le_half_period 1 (x := a) one_ne_zero
      rw [abs_one] at t
      rw [eq]
      exact mul_le_of_le_one_right p.le (by linarith)
    rw [box,mem_Icc]
    exact_mod_cast abs_le.mp h
  rw [gridPt,hj,mul_div_cancel_left₀ _ p.ne',hx]

def envelope (j : ℤ) := 12 / ((|(j:ℝ)|+1) * (|(j:ℝ)|+2))
theorem envelope_nn (j : ℤ) : 0 ≤ envelope j := by unfold envelope; positivity

theorem envelope_sum (N : ℕ) :
    ∑ j ∈ box N, envelope j = 18 - 24 / ((N:ℝ)+2) := by
  induction N with
  | zero => norm_num [box,envelope]
  | succ n ih =>
    have eq : box (n+1) = insert (-((n:ℤ)+1)) (insert ((n:ℤ)+1) (box n)) := by
      ext i
      simp only [box,mem_insert,mem_Icc]
      omega
    have a : -((n:ℤ)+1) ∉ insert ((n:ℤ)+1) (box n) := by
      simp only [box,mem_insert,mem_Icc]; omega
    have b : (n:ℤ)+1 ∉ box n := by rw [box,mem_Icc]; omega
    rw [eq,sum_insert a,sum_insert b,ih]
    simp only [envelope,Int.cast_neg,abs_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,
      abs_of_pos (by positivity : (0:ℝ) < n+1),Nat.cast_succ]
    field_simp
    ring

theorem envelope_bound {N : ℕ} (hn : 0 < N) {a : Tor} {j : ℤ}
    (hj : |(j:ℝ)| ≤ N*‖a‖ + 3/2) : K N a ≤ envelope j := by
  have nn := abs_nonneg (j:ℝ)
  unfold envelope
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt |(j:ℝ)| 2 with h|h
  · have b : (|(j:ℝ)|+1)*(|(j:ℝ)|+2) ≤ 12 := by nlinarith
    exact (mul_le_of_le_one_left (by positivity) (K_le _ _)).trans b
  have m : (|(j:ℝ)|+1)*(|(j:ℝ)|+2) ≤ 12*(2*N*‖a‖)^2 := by
    have b : 2*|(j:ℝ)| - 3 ≤ 2*N*‖a‖ := by linarith
    nlinarith [pow_le_pow_left₀ (by linarith) b 2]
  apply (mul_le_mul_of_nonneg_left m (K_nn _ _)).trans
  linarith [K_decay hn a]

def gridWeight (N : ℕ) (a : Tor) :=
  ∑ j ∈ box N, if gridPt N j = a then envelope j else 0

theorem gridWeight_nn (N : ℕ) (a : Tor) : 0 ≤ gridWeight N a := by
  apply sum_nonneg
  intro j _
  split
  · exact envelope_nn _
  exact le_rfl

theorem gridWeight_le (N : ℕ) (s : Finset Tor) :
    ∑ a ∈ s, gridWeight N a ≤ 18 := by
  unfold gridWeight
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ box N, envelope j := by
      apply sum_le_sum
      intro j _
      rw [sum_ite_eq]
      split
      · exact le_rfl
      exact envelope_nn _
    _ ≤ 18 := by rw [envelope_sum]; exact sub_le_self _ (by positivity)

theorem round_majorant {N : ℕ} (hn : 0 < N) (a b c : Tor) :
    K N (a-(b-c)) ≤ gridWeight N (rounded N a - (rounded N b - rounded N c)) := by
  let u := a-(b-c)
  let v := rounded N a - (rounded N b - rounded N c)
  have per : (N:ℤ) • v = 0 := by simp [v,rounded,smul_sub,grid_period hn]
  obtain ⟨j,hj,eq,d⟩ := grid_index hn v per
  have nn (i) (_ : i ∈ box N) : 0 ≤ if gridPt N i = v then envelope i else 0 :=
    by split; exact envelope_nn i; exact le_rfl
  have t := single_le_sum nn hj
  rw [ite_eq_left eq] at t
  apply le_trans _ t
  apply envelope_bound hn
  have k' : ‖v‖ ≤ ‖u‖ + (‖a-rounded N a‖ + (‖b-rounded N b‖ + ‖c-rounded N c‖)) := by
    have q := norm_sub_le u ((a-rounded N a) - ((b-rounded N b)-(c-rounded N c)))
    rw [show u - ((a-rounded N a) - ((b-rounded N b)-(c-rounded N c))) = v by
      unfold u v; abel] at q
    exact q.trans (add_le_add le_rfl ((norm_sub_le _ _).trans
      (add_le_add le_rfl (norm_sub_le _ _))))
  rw [d]
  change _ ≤ N*‖u‖ + 3/2
  linarith [mul_le_mul_of_nonneg_left k' (Nat.cast_nonneg N),rounded_dist hn a,
    rounded_dist hn b,rounded_dist hn c]
#print axioms round_majorant
end Folk
