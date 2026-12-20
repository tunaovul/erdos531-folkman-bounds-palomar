module

public import Erdos531FolkmanBounds.Lower.Counts

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N n q d y t : ℕ}

def middle (k : ℕ) := k.choose (k/2)
def term (n N y t : ℕ) := y^t * (N-y)^(n-t) * n.choose t
def tail (n N y : ℕ) := N^n - (N-y)^n

theorem choose_pow (n d : ℕ) : d.factorial * n.choose d ≤ n^d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _

theorem scale_term (ht : t ≤ n) :
    n.factorial * ((y-1).choose t * (N-y).choose (n-t)) ≤ term n N y t := by
  calc
    _ = (t.factorial * (y-1).choose t) * ((n-t).factorial * (N-y).choose (n-t)) * n.choose t := by
      rw [← Nat.choose_mul_factorial_mul_factorial ht]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      ((choose_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) (choose_pow _ _))

/-- Equation (3) at one dyadic value, multiplied by (k−1)!. -/
theorem bernstein (A : Family (n+1)) (ha : ∀ a ∈ A, Good N a)
    (hy : ∀ a ∈ A, y ∈ sums a) :
    n.factorial * A.card ≤ ∑ t ∈ range (n+1), (n+1).choose (t+1) * term n N y t := by
  refine (Nat.mul_le_mul_left _ (count_at A ha hy)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (scale_term (Nat.le_of_lt_succ (mem_range.mp ht)))

theorem at_bound (A : Family (n+1)) (ha : ∀ a ∈ A, Good N a)
    (hy : ∀ a ∈ A, y ∈ sums a) (hl : y ≤ N) :
    n.factorial * A.card ≤ middle (n+1) * tail n N y + (n+1)*N^n := by
  have he : tail n N y = ∑ t ∈ range n, term n N y (t+1) := by
    have he : N^n = ∑ t ∈ range (n+1), term n N y t := by
      simpa [term, Nat.add_sub_of_le hl] using add_pow y (N-y) n
    rw [sum_range_succ'] at he
    have h0 : term n N y 0 = (N-y)^n := by simp [term]
    unfold tail
    omega
  refine (bernstein A ha hy).trans ?_
  rw [sum_range_succ', he, mul_sum]
  apply Nat.add_le_add
  · exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _)
  · simpa [term] using Nat.mul_le_mul_left (n+1) (Nat.pow_le_pow_left (Nat.sub_le N y) n)

theorem tail_scaled (n N y : ℕ) : N * tail n N y ≤ n * y * N^n := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    have h : tail (n+1) N y ≤ tail n N y * N + y * N^n := by
      unfold tail
      rw [pow_succ, pow_succ, Nat.sub_mul]
      have hp := Nat.mul_le_mul_left y (Nat.pow_le_pow_left (Nat.sub_le N y) n)
      have e : (N-y)^n * N ≤ (N-y)^n * (N-y) + y * N^n := by
        rw [mul_comm y]
        exact (show (N-y)^n * N ≤ (N-y)^n * ((N-y) + y) from
          Nat.mul_le_mul_left _ (by omega)).trans (by rw [mul_add]; rw [mul_comm y, mul_comm y] at hp; omega)
      omega
    refine (Nat.mul_le_mul_left N h).trans ?_
    rw [mul_add, ← mul_assoc, pow_succ]
    calc
      _ ≤ n*y*N^n * N + N * (y * N^n) := Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = _ := by ring

theorem tail_sum (hN : 0 < N) (ht : n ≤ 2^t) (l : ℕ) (hl : 2^l * q ≤ N) :
    ∑ j ∈ range (l+1), tail n N (2^j*q) ≤ (t+2)*N^n := by
  have crude (r s : ℕ) : ∑ j ∈ range s, tail n N (2^(r+j)*q) ≤ s*N^n := by
    simpa using (sum_le_card_nsmul (range s) (fun j => tail n N (2^(r+j)*q)) (N^n)
      (fun j _ => Nat.sub_le _ _))
  by_cases h : l < t
  · simpa using (crude 0 (l+1)).trans (Nat.mul_le_mul_right (N^n) (show l+1 ≤ t+2 by omega))
  let r := l - t + 1
  have he : r + t = l+1 := by unfold r; omega
  rw [← he, sum_range_add, add_comm t, add_mul]
  refine Nat.add_le_add ?_ (crude r t)
  apply le_of_mul_le_mul_left _ hN
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range r, n * (2^j*q) * N^n := sum_le_sum fun j _ => tail_scaled _ _ _
    _ = n * ((∑ j ∈ range r, 2^j)*q) * N^n := by rw [← sum_mul, ← mul_sum, ← sum_mul]
    _ ≤ 2^t * (2^r*q) * N^n := by
      rw [Nat.geomSum_eq (by decide : 2 ≤ 2)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (by simp)))
    _ = 2 * (2^l*q) * N^n := by
      rw [← mul_assoc, ← pow_add, add_comm t, he, pow_succ]
      ring
    _ ≤ _ := (Nat.mul_le_mul_right (N^n) (Nat.mul_le_mul_left 2 hl)).trans (by exact le_of_eq (by ring))

/-- (4) for ordered tuples, with any integer cutoff t satisfying 2^t ≥ k−1. -/
theorem count_bit (A : Family (n+1)) (ha : ∀ a ∈ A, Good N a)
    (hq : ∀ a ∈ A, q ∈ bits (sums a)) (ht : n ≤ 2^t) :
    n.factorial * A.card ≤ (middle (n+1) * (t+2) + (n+1)*H N)*N^n := by
  by_cases hn : A.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨a,h⟩ := hn
  obtain ⟨_,_,j,_,_,hp,hl⟩ := witness (ha a h) (hq a h)
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hl
  have hd := (Nat.le_div_iff_mul_le hp).mpr hl
  have hdiv : 0 < N / q := lt_of_lt_of_le (by positivity) hd
  let l := Nat.log 2 (N/q)
  have hb : 2^l * q ≤ N := (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self _ hdiv.ne')
  let P := fun (j : ℕ) (a : Tuple (n+1)) => 2^j*q ∈ sums a
  have hc : A.card ≤ ∑ j ∈ range (l+1), (A.filter (P j)).card := by
    apply cover A _ P _ _ (fun _ _ => le_rfl)
    intro a ha'
    obtain ⟨u,hu,j,_,he,_,hj⟩ := witness (ha a ha') (hq a ha')
    exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le Nat.one_lt_two
      ((Nat.le_div_iff_mul_le hp).mpr hj))),mem_image.mpr ⟨u,mem_supports.mpr hu,he⟩⟩
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (l+1), (middle (n+1) * tail n N (2^j*q) + (n+1)*N^n) := by
      apply sum_le_sum
      intro j hj
      exact at_bound _ (fun a h => ha a (mem_filter.mp h).1) (fun a h => (mem_filter.mp h).2)
        ((Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ
          (mem_range.mp hj)))).trans hb)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, add_mul (middle _ * _), mul_assoc]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (tail_sum hN ht l hb)) ?_
      have hh : l+1 ≤ H N := Nat.succ_le_succ (Nat.log_mono_right (Nat.div_le_self _ _))
      exact (Nat.mul_le_mul_right _ hh).trans (by exact le_of_eq (by ring))

#print axioms choose_pow
#print axioms scale_term
#print axioms bernstein
#print axioms at_bound
#print axioms tail_scaled
#print axioms tail_sum
#print axioms count_bit
end FolkLower
