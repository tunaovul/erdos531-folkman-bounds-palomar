module

public import Erdos531FolkmanBounds.Tower4.PeakGain

/-! REPORT7 §7 lines 334–367. Iterating the two-colour potential
proves the counting assertion and hence the finite sums statement. -/

@[expose] public section

noncomputable section
namespace Folk
variable {k m : ℕ}

theorem count_step (hk : 2 ≤ k) (hm : 1 ≤ m) (mk : m+1 ≤ k) (prev : CountAt k m) :
    CountAt k (m+1) := by
  intro n χ miss large
  by_contra fail
  have run (j : ℕ) (hj : j ≤ restarts k) :
      ∃ d L A, Peaks n χ d L A ∧ n ≤ L ^ (baseR k m ^ j) ∧
        (j:ℝ) * (increment k / 2) ≤ peakSum n χ A := by
    induction j with
    | zero =>
      have np : 0 < n := lt_of_lt_of_le (by positivity) large
      obtain ⟨A,a⟩ := peaks_exist χ Nat.one_pos np (le_of_eq (one_mul n))
      exact ⟨1,n,A,a,by rw [pow_zero,pow_one],by simpa using (peakSum_bounds n χ A).1⟩
    | succ j ih =>
      have bd : j ≤ restarts k := by omega
      obtain ⟨d,L,A,a,current,low⟩ := ih bd
      have size := restart_size hk hm bd large current
      have h := raise_of_failure hk hm mk prev miss fail a size
        (restart_finish hk hm bd current)
      obtain ⟨d',L',B,b,len,gain⟩ := peakSum_gain hk a h
      refine ⟨d',L',B,b,restart_next current len,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left low _).trans gain
  obtain ⟨_,_,A,_,_,low⟩ := run (restarts k) le_rfl
  exact (not_lt_of_ge (low.trans (peakSum_bounds n χ A).2)) (peakSum_limit hk)

theorem count_at (hk : 2 ≤ k) (hm : 1 ≤ m) (mk : m ≤ k) : CountAt k m := by
  induction m,hm using Nat.le_induction with
  | base => exact majority hk
  | succ m hm ih => exact count_step hk hm mk (ih (by omega))

theorem counting : Counting := by
  intro k m n χ hk hm mk miss large
  obtain ⟨R,c,inside,chain,long,rate⟩ := count_at hk hm mk n χ miss large
  exact ⟨R,c,inside,chain,long,(rate_iff hk R n χ c).mp rate⟩

theorem section7 : Section7 := section7_of_count counting

#print axioms counting
#print axioms section7
end Folk
