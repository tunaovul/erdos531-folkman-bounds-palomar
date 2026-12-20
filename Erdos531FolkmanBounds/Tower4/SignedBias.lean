module

public import Erdos531FolkmanBounds.Tower4.CountingScales

/-! REPORT7 §7 lines 359–361. Signed and absolute biases on all
partition pieces, including the discarded points. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k H : ℕ} {f : ℕ → ℝ}

def LowParts (k H : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 H → AP A → H ≤ A.card ^ bigB k →
    (∑ i ∈ A, f i) ≤ increment k * A.card

theorem signed_bound (hk : 2 ≤ k) (hf : ∀ i, |f i| ≤ 1) (low : LowParts k H f)
    (p : PartitionBias k H f) :
    (∑ i ∈ Icc 1 H, f i) + H*u k k ≤ (2*increment k+u k k^3)*H := by
  obtain ⟨D,parts,cov,dis,a,b⟩ := p
  have bound (A) (m : A ∈ D) :
      (∑ i ∈ A, f i) + (if H ≤ A.card^bigB k then |∑ i ∈ A, f i| else 0) ≤
      2*increment k*A.card + (if A.card^bigB k < H then (A.card:ℝ) else 0) := by
    have nn : 0 ≤ increment k * A.card := mul_nonneg (increment_pos hk).le (Nat.cast_nonneg _)
    by_cases l : H ≤ A.card ^ bigB k
    · have sub : A ⊆ Icc 1 H := by rw [← cov]; exact fun i mi => mem_biUnion.mpr ⟨A,m,mi⟩
      have t := low A sub (parts A m) l
      rw [ite_eq_left l,ite_eq_right l.not_gt,abs_eq_max_neg]
      rcases le_total (∑ i ∈ A, f i) (-(∑ i ∈ A, f i)) with h|h
      · rw [max_eq_right h]; linarith
      rw [max_eq_left h]; linarith
    rw [ite_eq_right l,ite_eq_left (lt_of_not_ge l)]
    have t := sum_le_sum (s := A) fun i _ => (le_abs_self _).trans (hf i)
    rw [sum_const,nsmul_eq_mul,mul_one] at t
    linarith
  have t := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at t
  have s : ∑ A ∈ D, ∑ i ∈ A, f i = ∑ i ∈ Icc 1 H, f i := by rw [← cov,sum_biUnion dis]; rfl
  have c : ∑ A ∈ D, (A.card:ℝ) = H := by
    have h : ∑ A ∈ D, A.card = H := by
      simpa only [cov,id_eq,Nat.card_Icc,Nat.add_sub_cancel] using (card_biUnion dis).symm
    exact_mod_cast h
  rw [s,c] at t
  linarith

theorem low_whole (h : LowParts k H f) (hp : 0 < H) :
    avg (Icc 1 H) f ≤ increment k := by
  have ap : AP (Icc 1 H) := by
    refine ⟨1,1,H,by decide,hp,?_⟩
    ext i
    simp only [mem_Icc,mem_image,mem_range,one_mul]
    exact ⟨fun _ => ⟨i-1,by omega,by omega⟩,by rintro ⟨i,u,rfl⟩; omega⟩
  have c : (Icc 1 H).card = H := by simp
  rw [avg,div_le_iff₀ (by rw [c]; positivity)]
  exact h _ (Subset.refl _) ap (by rw [c]; exact Nat.le_self_pow (bigB_pos k).ne' _)

theorem low_comparison {z : ℝ} (hk : 2 ≤ k) (big : 2^bigB k ≤ H)
    (hf : ∀ i, |f i| ≤ 1) (supp : ∀ i, i ∉ Icc 1 H → f i = 0)
    (low : LowParts k H f) (bound : -1 ≤ z)
    (cs : U k (8*k*H) f < u k 0 → -csError k ≤ z) :
    avg (Icc 1 H) f ≤ u k k*z + (3*u k k^3 + u k k*csError k) := by
  have a := u_pos hk k
  have hp : 0 < H := lt_of_lt_of_le (by positivity) big
  have b : increment k ≤ u k k^3 := pow_le_pow_of_le_one a.le (u_unit hk k) (by decide)
  rcases lt_or_ge (U k (8*k*H) f) (u k 0) with m|m
  · linarith [low_whole low hp,mul_le_mul_of_nonneg_left (cs m) a.le,pow_pos a 3]
  have w := signed_bound hk hf low (localInverse k H f hk big hf supp m)
  have d : avg (Icc 1 H) f + u k k ≤ 2*increment k+u k k^3 := by
    rw [avg,show (Icc 1 H).card = H by simp,← le_sub_iff_add_le,
      div_le_iff₀ (by positivity)]
    linarith
  linarith [mul_le_mul_of_nonneg_left bound a.le,mul_pos a (a.trans_le (u_error hk))]

#print axioms low_comparison
end Folk
