module

public import Erdos531FolkmanBounds.Tower4.Mixed

/-! REPORT7 §5.2 lines 258–260. Planar comparisons with arbitrary
initial spacings, including an unchanged coordinate. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {U V L T N p q : ℕ} {s r : ℝ}
def Move (U L p : ℕ) (s : ℝ) := p = 1 ∧ U = L ∨ (p:ℝ)*L ≤ s*U

theorem mean_t (W : Plane) (A B : ℕ) (hu : 0 < U) (hv : 0 < V) (ht : 0 < T)
    (hs : 0 ≤ s) (fit : Move V T q s) :
    W.mean A B U V ≤ W.mean A (B*q) U T + 2*s := by
  rcases fit with ⟨rfl,rfl⟩|fit
  · rw [mul_one]
    exact le_add_of_nonneg_right (by positivity)
  unfold Plane.mean
  rw [← av_re,← av_re (N := U) (fun x => av T (fun t => W.W (A*x) (↑(B*q:ℕ)*t)))]
  apply av_loss hu
  intro x
  simpa only [Nat.cast_mul,mul_assoc] using
    ((W.rowAdm (A*x)).dilate (B:ℤ)).change hv ht hs fit

theorem mean_move (W : Plane) (A B : ℕ) (hu : 0 < U) (hv : 0 < V) (hl : 0 < L)
    (ht : 0 < T) (hs : 0 ≤ s) (fx : Move U L p s) (ft : Move V T q s) :
    W.mean A B U V ≤ W.mean (A*p) (B*q) L T + 4*s := by
  have a := mean_t W A B hu hv ht hs ft
  have b := mean_t W.dual (B*q) A ht hu hl hs fx
  rw [mean_swap W A (B*q)] at a
  rw [mean_swap W (A*p) (B*q)]
  linarith

theorem mean_contract (W : Plane) (hu : 0 < U) (hv : 0 < V) (hl : 0 < L)
    (ht : 0 < T) (hs : 0 ≤ s) (fx : Move U L p s) (ft : Move V T q s) :
    W.mean 1 1 U V ≤ W.mean p q L T + 4*s := by
  simpa only [one_mul] using mean_move W 1 1 hu hv hl ht hs fx ft

abbrev τr (r : ℝ) := r^(10^7:ℕ)
abbrev ζr (r : ℝ) := r^(10^8:ℕ)
abbrev tol (r : ℝ) := r^(2*10^8:ℕ)

theorem length_fits (hr : 0 < r) (sm : r ≤ 1/2^30) (big : r⁻¹^(10^8:ℕ) ≤ N)
    (m : L ∈ lengths N r) :
    0 < L ∧ Move N L 1 (r^1000) ∧ tol r * N ≤ ζr r * L := by
  have u : r ≤ 1 := by linarith
  have hn : 0 < N := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < r⁻¹^(10^8:ℕ)) big)
  have a (d : ℕ) (hd : 1000 ≤ d) (up : d ≤ 40000) :
      0 < shrink N r d ∧ Move N (shrink N r d) 1 (r^1000) ∧
      tol r * N ≤ ζr r * shrink N r d := by
    obtain ⟨p,b,_,c⟩ := scale_bounds hr sm (by omega : 0 < d) (by omega) big
    refine ⟨p,Or.inr ?_,?_⟩
    · rw [Nat.cast_one,one_mul]
      exact b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le u hd)
        (Nat.cast_nonneg _))
    have e : 3*tol r * r⁻¹^d ≤ ζr r := by
      rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      unfold ζr tol
      rw [← pow_add]
      linarith [pow_gap hr sm (show 10^8+d < 2*10^8 by omega),pow_pos hr (2*10^8)]
    have t : 0 ≤ tol r := by unfold tol; positivity
    linarith [mul_le_mul_of_nonneg_left c t,
      mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (shrink N r d)),
      mul_nonneg t (Nat.cast_nonneg N)]
  simp only [lengths,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨hn,Or.inl ⟨rfl,rfl⟩,mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr.le u (by decide)) (Nat.cast_nonneg _)⟩
  · exact a _ le_rfl (by decide)
  · exact a _ (by decide) (by decide)
  · exact a _ (by decide) le_rfl

theorem TestKind.stat_J (W : Plane) (N : ℕ) :
    TestKind.J.stat false W N = W.mean 1 1 N N := (mean_eq _ _ _).symm

theorem TestKind.stat_zoom (W : Plane) (a b N : ℕ) :
    TestKind.J.stat false (W.zoom a b) N = W.mean a b N N := by
  rw [TestKind.stat_J]
  simp [Plane.mean,Plane.zoom]

#print axioms mean_contract
#print axioms length_fits
end Folk
