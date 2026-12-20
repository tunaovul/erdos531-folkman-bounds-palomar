module

public import Erdos531FolkmanBounds.Tower4.StepSizes

/-! REPORT7 §4, the spacing dichotomy and final assembly. -/

@[expose] public section

open Finset
namespace Folk

theorem many_hits {m T : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (big : r⁻¹^130 ≤ m) (ht : 0 < T) (room : (m:ℝ) ≤ r^1000*T)
    (b : Tor) (hits : r^120 < av m (fun n => hit T r (n • b))) :
    ∃ l : ℕ, 1 ≤ l ∧ (l:ℝ) ≤ r⁻¹^130 ∧ m*‖l • b‖ ≤ 4*r⁻¹^250*(r⁻¹^200/T) := by
  let S := (box m).filter fun n => ‖n • b‖ ≤ r⁻¹^200/T
  have p : (0:ℝ) < m := lt_of_lt_of_le (by positivity) big
  have hm : 0 < m := by exact_mod_cast p
  have eq : av m (fun n => hit T r (n • b)) = ∑ n ∈ S, D m n := by
    simp only [av,hit,S,sum_filter,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [eq] at hits
  apply spacing hr sm big (hit_tiny hr sm ht room) b S (filter_subset _ _)
    (fun n mn => (mem_filter.mp mn).2)
  have k := hits.trans_le (sum_le_sum (s := S) (fun n _ => D_le hm n))
  rwa [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,lt_div_iff₀ p] at k

theorem refine_step {m T M : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (ht : 0 < T) (fit : (M:ℝ) ≤ r^1000*m) {b : Tor}
    (step : m*‖b‖ ≤ 4*r⁻¹^250*(r⁻¹^200/T)) {x : ℤ} (hx : x ∈ box T) :
    M*‖x • b‖ ≤ r^400 := by
  have u : (0:ℝ) < T := by exact_mod_cast ht
  have g : |(x:ℝ)| ≤ T := by rw [abs_le]; rw [box,mem_Icc] at hx; exact_mod_cast hx
  have k : ‖x • b‖ ≤ (T:ℝ)*‖b‖ :=
    (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))
  calc
    _ ≤ (r^1000*m)*((T:ℝ)*‖b‖) := mul_le_mul fit k (norm_nonneg _) (by positivity)
    _ = r^1000*T*(m*‖b‖) := by ring
    _ ≤ r^1000*T*(4*r⁻¹^250*(r⁻¹^200/T)) :=
      mul_le_mul_of_nonneg_left step (by positivity)
    _ = 4*r^550 := by
      rw [inv_pow,inv_pow,show r^1000 = r^550*r^250*r^200 by ring]
      field_simp
    _ ≤ r^400 := by
      linarith [pow_pos hr 550,pow_gap hr sm (show 400 < 550 by decide)]

theorem section4 : Section4 := by
  intro W N r a Q P M t sl fits near
  have hr := t.pos
  have sm := t.small
  obtain ⟨big,mM,root⟩ := tenth_bounds hr sm fits.2.2.2
  let m := mLen M
  let n := shrink m r 1000
  let T := shrink N r 20000
  let L := shrink N r 1000
  have u : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (by linarith)
  have hu : 1 ≤ r⁻¹^130 := one_le_pow₀ u
  have big' : r⁻¹^130 ≤ m := (pow_le_pow_right₀ u (by decide : 130 ≤ 2000)).trans big
  obtain ⟨hn,small,mn,_⟩ := scale_bounds hr sm (show 0 < 1000 by decide)
    (show 1000 < 2000 by decide) big
  have nm : n ≤ m := by unfold n m; omega
  have hm : 0 < m := lt_of_lt_of_le hn nm
  have nM : n ≤ M := nm.trans mM
  have hL := axisScale t 1000 (by decide) (by decide)
  have hT := axisScale t 20000 (by decide) (by decide)
  have fq : (Q:ℝ)*m ≤ r^1000*L :=
    (le_mul_of_one_le_left (by positivity) hu).trans
      (step_room hL hr sm fits (le_max_left _ _) mM)
  have fp : (P:ℝ)*n ≤ r^1000*T :=
    (le_mul_of_one_le_left (by positivity) hu).trans
      (step_room hT hr sm fits (le_max_right _ _) nM)
  have hit_eq : (fun x : ℤ => hit T r (((Q:ℤ)*x) • a)) =
      fun x => hit T r (x • (Q • a)) := by
    funext x
    rw [mul_comm,mul_smul,natCast_zsmul]
  by_cases few : av m (fun x => hit T r (((Q:ℤ)*x) • a)) ≤ r^120
  · refine ⟨1,le_rfl,?_,?_⟩
    · rw [Nat.cast_one]
      exact one_le_pow₀ u
    rw [one_mul]
    exact rare_gain t sl hm hn small fq fp (fun _ hx => step_phase nm root near hx) few
  have room : (m:ℝ) ≤ r^1000*T := by
    have h : 1 ≤ max Q P := le_trans (show 1 ≤ Q from fits.1) (le_max_left _ _)
    have v := step_room hT hr sm fits h mM
    rw [Nat.cast_one,one_mul] at v
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hu).trans v
  rw [hit_eq] at few
  obtain ⟨l,lp,lb,step⟩ := many_hits hr sm big' hT.pos room (Q • a) (lt_of_not_ge few)
  refine ⟨l,lp,lb.trans (pow_le_pow_right₀ u (by decide : 130 ≤ 300)),?_⟩
  have f : ((l*Q:ℕ):ℝ)*n ≤ r^1000*L := by
    rw [Nat.cast_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_right lb (by positivity)).trans
      (step_room hL hr sm fits (le_max_left _ _) nM)
  apply frequent_gain t sl hn f fp
  intro x hx
  rw [smul_comm (l*Q) x,mul_smul]
  exact refine_step hr sm hT.pos small step hx
#print axioms section4
end Folk
