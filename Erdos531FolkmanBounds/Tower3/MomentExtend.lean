module

public import Erdos531FolkmanBounds.Tower3.MomentComplete

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {m k : ℕ} {α : ℝ} {P : Prog} {g : ℕ → ℝ}

theorem reserve_top (hk : 2 ≤ k) (mk : m ≤ k) (ha : γ k ≤ α) :
    2*chance k m + m*eta k ≤ threshold k α m := by
  have gp := (floor_pos k).trans_le (floor_mean hk)
  have b := (chance_mean hk m).trans (pow_le_pow_left₀ gp.le ha _)
  have t : 4*m*eta k ≤ 1/(rare k:ℝ) := by
    apply le_trans _ (eta_rare hk)
    have := eta_pos k; gcongr
  apply le_trans _ (threshold_lower mk (gp.le.trans ha))
  have u := mul_le_mul_of_nonneg_right (slack_small mk)
    (pow_nonneg (gp.le.trans ha) (2^m))
  linarith only [u,b,t,chance_large hk mk,chance_pos k m]

theorem sums_range (h : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (x : Fin m → ℕ) :
    0 ≤ sumsProd g x ∧ sumsProd g x ≤ 1 := by
  have e (i : Subsets m) : 0 ≤ payload g 0 ∅ i (∑ j ∈ i, x j) ∧
      payload g 0 ∅ i (∑ j ∈ i, x j) ≤ 1 := by
    by_cases b : i = ∅
    · simp [payload,b]
    simpa [payload,b] using h (∑ j ∈ i, x j)
  unfold sumsProd systemProd
  exact ⟨prod_nonneg fun i _ => (e i).1,
    prod_le_one₀ (fun i _ => (e i).1) (fun i _ => (e i).2)⟩

theorem completion (hk : 2 ≤ k) (mk : m ≤ k)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (peak : γ k ≤ P.avgOn g)
    (x : Fin m → ℕ) (small : ∀ i, (x i:ℝ) ≤ eta k*P.len) :
    let u := sumsProd g (fun i => P.step*x i)
    2*chance k m*(u - failure k (profile P g) (liftN x)) ≤ u * top P g x := by
  intro u
  have a : 0 ≤ u ∧ u ≤ 1 := sums_range hg _
  have p := chance_pos k m
  have b := top_nn P g hg x
  rw [failure,flag]
  split
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr a.2)).trans
      (mul_nonneg a.1 b)
  next high =>
    have t := reserve_top hk mk (peak.trans_eq (profile_mean P g).symm)
    have lower := (t.trans (le_of_not_gt high)).trans (top_bound P g hg x small)
    rw [sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_add_le_add_right lower) a.1

theorem extend (hk : 2 ≤ k) (mk : m ≤ k) (R : Fin m → Prog)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (peak : γ k ≤ P.avgOn g)
    (small : ∀ i j, j < (R i).len → ((R i).atIndex j:ℝ) ≤ eta k*P.len)
    (rarely : joint R (fun x => failure k (profile P g) (liftN x)) ≤ chance k m/2)
    (old : chance k m ≤ Folk.rate (grow R P.hd) g) :
    chance k (m+1) ≤ Folk.rate (stack (grow R P.hd) P) g := by
  rw [rate_stack, chance_step]
  rw [rate_lower] at old
  let u (x : Fin m → ℕ) := sumsProd g (fun i => P.step*x i)
  let v (x : Fin m → ℕ) := failure k (profile P g) (liftN x)
  have t : 2*chance k m*(joint R u - joint R v) ≤ joint R (fun x => u x * top P g x) := by
    unfold joint
    rw [← avg_sub,← avg_mul]
    apply avg_mono
    intro x hx
    exact completion hk mk hg peak (values R x)
      (fun i => small i _ (mem_range.mp (Fintype.mem_piFinset.mp hx i)))
  apply le_trans _ t
  have q : chance k m/2 ≤ joint R u - joint R v := by
    change chance k m ≤ joint R u at old
    change joint R v ≤ _ at rarely
    linarith
  exact (by ring : chance k m ^ 2 = 2*chance k m*(chance k m/2)).le.trans
    (mul_le_mul_of_nonneg_left q (by have := chance_pos k m; positivity))

#print axioms reserve_top
#print axioms sums_range
#print axioms completion
#print axioms extend
end Folk.Moment
