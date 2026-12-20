module

public import Erdos531FolkmanBounds.Lower.Orderings
public import Erdos531FolkmanBounds.Lower.Product

/-! The lower bound for Folkman numbers, with opposite colours on doubling. -/

@[expose] public section

open Finset LocalLemma
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N : ℕ}

/-- Index events by their sets of nonempty subset sums. -/
def candidates (k N : ℕ) :=
  ((range (N+1)).powerset).filter fun R => ∃ a : Tuple k, Good N a ∧ sums a = R

abbrev Candidate (k N : ℕ) := ↥(candidates k N)

theorem mem_candidates {a : Tuple k} (ha : Good N a) : sums a ∈ candidates k N := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,a,ha,rfl⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (Nat.lt_succ_of_le (ha.bounds u (mem_supports.mp hu)).2)

theorem represented (R : Candidate k N) : ∃ a : Tuple k, Good N a ∧ sums a = R.val :=
  (mem_filter.mp R.property).2

def rep (R : Candidate k N) : Tuple k := Classical.choose (represented R)

theorem good_rep (R : Candidate k N) : Good N (rep R) :=
  (Classical.choose_spec (represented R)).1

theorem sums_rep (R : Candidate k N) : sums (rep R) = R.val :=
  (Classical.choose_spec (represented R)).2

theorem distinct_rep : Distinct (@rep k N) := by
  intro i j e f h
  apply Subtype.ext
  rw [← sums_rep i, ← sums_rep j, ← perm_sums (rep i) e, ← perm_sums (rep j) f, h]

def key (N q : ℕ) : Fin (N+1) := ⟨q % (N+1), Nat.mod_lt _ (by omega)⟩
def coords (R : Candidate k N) := (bits R.val).image (key N)
def E (R : Candidate k N) := bad (key N) R.val
def x (R : Candidate k N) : ℝ := 11 * (weight k R.val : ℝ) / (2^(2^k) : ℕ)

theorem key_val (R : Candidate k N) {q : ℕ} (hq : q ∈ bits R.val) :
    (key N q).val = q := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
  have hl := mem_range.mp (mem_powerset.mp (mem_filter.mp R.property).1 hn)
  exact Nat.mod_eq_of_lt ((Nat.ordCompl_le n 2).trans_lt hl)

theorem coord_iff (R : Candidate k N) (j : Fin (N+1)) :
    j ∈ coords R ↔ j.val ∈ bits R.val := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    rwa [key_val R hq]
  · intro h
    exact mem_image.mpr ⟨j.val,h,Fin.ext (key_val R h)⟩

theorem coord_card (R : Candidate k N) : (coords R).card = (bits R.val).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact (key_val R hi).symm.trans ((congrArg Fin.val he).trans (key_val R hj))

theorem coord_size (R : Candidate k N) : (bits R.val).card ≤ 2^k-1 := by
  rw [← sums_rep R, ← supports_card k]
  exact card_image_le.trans card_image_le

theorem coord_nonempty (hk : 10 ≤ k) (R : Candidate k N) : (coords R).Nonempty := by
  have hu : (univ : Support k).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  unfold coords
  rw [← sums_rep R]
  exact ((show (supports k).Nonempty from ⟨univ,mem_supports.mpr hu⟩).image _).image _ |>.image _

theorem coord_load (hk : 10 ≤ k) (h : Fits k N) (hp : Large k N)
    (j : Fin (N+1)) (T : Finset (Candidate k N)) (ht : ∀ i ∈ T, j ∈ coords i) :
    ((2^k : ℕ) : ℝ) * (∑ i ∈ T, x i) ≤ 1 := by
  have hh := budget hk h hp (a := rep) (B := T) good_rep distinct_rep
    (q := j.val) (fun i hi => by rw [sums_rep]; exact (coord_iff i j).mp (ht i hi))
  simp only [sums_rep] at hh
  unfold x
  rw [← sum_div, ← mul_sum, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hh

theorem prob_nat (R : Candidate k N) :
    (event (E R)).card * 2^(2^k) ≤ 4 * weight k R.val * Fintype.card (Fin (N+1) → Bool) := by
  have hb := bad_bound (key N) R.val
  change (event (E R)).card * 2^(coords R).card ≤ _ at hb
  rw [coord_card] at hb
  have he : 2^(2^k) = 2^(bits R.val).card * (2 * weight k R.val) := by
    unfold weight
    rw [← pow_succ', ← pow_add]
    congr 1
    have := coord_size R
    have := Nat.two_pow_pos k
    omega
  rw [he, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ hb).trans (le_of_eq (by ring))

theorem chance (R : Candidate k N) :
    11 * ((event (E R)).card : ℝ) ≤ 4 * x R * Fintype.card (Fin (N+1) → Bool) := by
  have he : ((event (E R)).card : ℝ) * (↑(2^(2^k) : ℕ) : ℝ) ≤
      4 * (weight k R.val : ℝ) * Fintype.card (Fin (N+1) → Bool) := by
    exact_mod_cast prob_nat R
  unfold x
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [he]

theorem avoid_all (hk : 10 ≤ k) (h : Fits k N) (hp : Large k N) :
    ∃ z : Fin (N+1) → Bool, ∀ R : Candidate k N, ¬ E R z := by
  have hm : 1 < ((2^k : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2^k by have := small_pow k; omega)
  have hs (R : Candidate k N) : ((coords R).card : ℝ) ≤ ((2^k : ℕ) : ℝ)-1 := by
    rw [coord_card, le_sub_iff_add_le]
    exact_mod_cast (show (bits R.val).card + 1 ≤ 2^k by
      have := coord_size R
      have := small_pow k
      omega)
  obtain ⟨z,hz⟩ := coordinate_avoidance (I := Candidate k N) (J := Fin (N+1)) (B := Bool)
    hm E coords x (fun R => bad_dep (key N) R.val) (coord_nonempty hk)
    hs (fun i => by unfold x; positivity) (coord_load hk h hp) chance univ
  exact ⟨z,fun R => hz R (mem_univ R)⟩

theorem nat_lower (hk : 10 ≤ k) (h : Fits k N) :
    ∃ χ : ℕ → Bool, ∀ a : Fin k → ℕ, (∀ i, 0 < a i) → ∑ i, a i ≤ N →
      ¬ ∃ c, ∀ T : Finset (Fin k), T.Nonempty → χ (∑ i ∈ T, a i) = c := by
  obtain ⟨L,hL,hf,hp⟩ := enlarge hk h
  obtain ⟨z,hz⟩ := avoid_all hk hf hp
  refine ⟨color (z ∘ key L), ?_⟩
  rintro a ha ht ⟨c,hc⟩
  have hg : Good L a := ⟨ha,ht.trans hL,dissociated ha _ c hc⟩
  apply hz ⟨sums a,mem_candidates hg⟩
  refine ⟨c, ?_⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (show y ∈ sums a from hy)
  exact hc u (mem_supports.mp hu)

#print axioms mem_candidates
#print axioms represented
#print axioms good_rep
#print axioms sums_rep
#print axioms distinct_rep
#print axioms key_val
#print axioms coord_iff
#print axioms coord_card
#print axioms coord_size
#print axioms coord_nonempty
#print axioms coord_load
#print axioms prob_nat
#print axioms chance
#print axioms avoid_all
#print axioms nat_lower
end FolkLower

theorem folkman_lower (k N : ℕ) (hk : 10 ≤ k)
    (hN : (N : ℝ) ^ (k - 1) ≤ (k.factorial * (k - 1).factorial : ℝ) *
      2 ^ (2 ^ k) / (32 * (2 ^ k) ^ 2)) :
    ∃ χ : ℕ → Bool, ∀ a : Fin k → ℕ, Function.Injective a → (∀ i, 0 < a i) → ∑ i, a i ≤ N →
      ¬ ∃ c, ∀ T : Finset (Fin k), T.Nonempty → χ (∑ i ∈ T, a i) = c := by
  have h : FolkLower.Fits k N := by
    unfold FolkLower.Fits
    rw [le_div_iff₀ (by positivity), mul_comm ((N : ℝ) ^ (k - 1))] at hN
    exact_mod_cast hN
  obtain ⟨χ,hχ⟩ := FolkLower.nat_lower hk h
  exact ⟨χ,fun a _ => hχ a⟩

#print axioms folkman_lower
