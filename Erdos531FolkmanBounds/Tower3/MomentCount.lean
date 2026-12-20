module

public import Erdos531FolkmanBounds.Tower3.MomentBranch

/-! Iterate the maximal-translate potential with the new success rates. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k m n j L T : ℕ}
def limit (k : ℕ) := 4*reciprocal k + 1

theorem cost_step (k m : ℕ) : countCost k (m+1) = stageCost k m ^ (10*reciprocal k) := by
  rw [countCost,stageCost]

theorem run_room (hk : 2 ≤ k) (hj : j ≤ limit k)
    {t : ℕ} (ht : t ≤ j+2) : stageCost k m ^ t ≤ countCost k (m+1) := by
  rw [cost_step]
  apply Nat.pow_le_pow_right (stage_pos hk m)
  have : 0 < reciprocal k := recip_pos k
  unfold limit at hj
  omega

theorem run_size (hk : 2 ≤ k) (hj : j ≤ limit k)
    (size : 2^(countCost k (m+1) ^ 2) ≤ n) (current : n ≤ L ^ (stageCost k m ^ j)) :
    Stage k m L := by
  apply stage_size hk
  apply power_transfer (pow_pos (stage_pos hk m) _) _ current
  apply le_trans _ size
  apply Nat.pow_le_pow_right (by decide)
  rw [← pow_add]
  exact (run_room hk hj (by omega)).trans (Nat.le_self_pow (by decide) _)

theorem run_next (current : n ≤ L ^ (stageCost k m ^ j)) (next : L ≤ T ^ stageCost k m) :
    n ≤ T ^ (stageCost k m ^ (j+1)) := by
  rw [pow_succ' (stageCost k m),pow_mul]
  exact current.trans (Nat.pow_le_pow_left next _)

theorem run_finish (hk : 2 ≤ k) (hj : j ≤ limit k)
    (current : n ≤ L ^ (stageCost k m ^ j)) (T : ℕ) (tp : 0 < T) (len : L ≤ T ^ stageCost k m) :
    n ≤ T ^ countCost k (m+1) :=
  (run_next current len).trans
    (Nat.pow_le_pow_right tp (run_room hk hj (by omega)))


theorem increase {d : ℕ} {χ : ℕ → Bool} {A : Bool → Prog} (hk : 2 ≤ k)
    (a : Peaks n χ d L A) (h : ∃ c, Improved k m (A c) (colourInd n χ c)) :
    ∃ d' L' B, Peaks n χ d' L' B ∧ L ≤ L' ^ stageCost k m ∧
      peakSum n χ A + bump k / 2 ≤ peakSum n χ B := by
  obtain ⟨c,Q,div,cost,len,gain⟩ := h
  rw [a.vol] at cost
  rw [a.len] at len
  rw [a.step] at div
  have q : Q.vol ≤ d*L := Nat.cast_le.mp
    (cost.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (eta_le k)))
  obtain ⟨B,b⟩ := peaks_exist χ Q.hd Q.hl (q.trans a.fit)
  refine ⟨_,_,B,b,len,?_⟩
  have up := gain.trans_le ((b.peak c).best Q (b.step c).symm (b.len c).symm)
  have down := peak_loss (P := A (!c)) (b.peak (!c)) (ε := eta k)
    (by rw [a.step,b.step]; exact div) (by rw [b.vol,a.vol]; exact cost)
  unfold peakSum
  cases c <;> simp only [Bool.not_true,Bool.not_false] at down <;>
    linarith only [up,down,eta_bump hk]

theorem impossible (k : ℕ) : 2 < (limit k : ℝ) * (bump k / 2) := by
  unfold limit reciprocal bump
  push_cast
  field_simp
  linarith

theorem extend_count (hk : 2 ≤ k) (hm : 1 ≤ m) (mk : m+1 ≤ k) (prev : Count k m) :
    Count k (m+1) := by
  intro n χ miss large
  by_contra fail
  have run (j : ℕ) (hj : j ≤ limit k) :
      ∃ d L A, Peaks n χ d L A ∧ n ≤ L ^ (stageCost k m ^ j) ∧
        (j:ℝ) * (bump k / 2) ≤ peakSum n χ A := by
    induction j with
    | zero =>
      have np : 0 < n := lt_of_lt_of_le (by positivity) large
      obtain ⟨A,a⟩ := peaks_exist χ Nat.one_pos np (le_of_eq (one_mul n))
      exact ⟨1,n,A,a,by rw [pow_zero,pow_one],by simpa using (peakSum_bounds n χ A).1⟩
    | succ j ih =>
      have bd : j ≤ limit k := by omega
      obtain ⟨d,L,A,a,current,low⟩ := ih bd
      have size := run_size hk bd large current
      have h := stage_raise hk hm mk prev miss fail a size
        (run_finish hk bd current)
      obtain ⟨d',L',B,b,len,gain⟩ := increase hk a h
      refine ⟨d',L',B,b,run_next current len,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left low _).trans gain
  obtain ⟨_,_,A,_,_,low⟩ := run (limit k) le_rfl
  exact (not_lt_of_ge (low.trans (peakSum_bounds n χ A).2)) (impossible k)

theorem count (hk : 2 ≤ k) (hm : 1 ≤ m) (mk : m ≤ k) : Count k m := by
  induction m,hm using Nat.le_induction with
  | base => exact initial hk
  | succ m hm ih => exact extend_count hk hm mk (ih (by omega))


#print axioms cost_step
#print axioms run_room
#print axioms run_size
#print axioms run_next
#print axioms run_finish
#print axioms increase
#print axioms impossible
#print axioms extend_count
#print axioms count
end Folk.Moment
