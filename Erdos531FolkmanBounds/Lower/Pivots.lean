module

public import Erdos531FolkmanBounds.Lower.Rank

@[expose] public section

open Finset Module
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N d q : ℕ}
abbrev Row (k : ℕ) := Fin k → ℚ
def dot (a : Fin k → ℕ) (v : Row k) := ∑ j, v j * (a j : ℚ)

theorem dot_span {a b : Fin k → ℕ} {v : Fin d → Row k}
    (h : ∀ i, dot a (v i) = dot b (v i)) {w : Row k}
    (hw : w ∈ Submodule.span ℚ (Set.range v)) : dot a w = dot b w := by
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => simp [dot]
  | add x y _ _ hx hy =>
    simp only [dot, Pi.add_apply, add_mul, sum_add_distrib] at *
    rw [hx,hy]
  | smul c x _ hx =>
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] at *
    rw [hx]

def unitRow (i : Fin k) : Row k := fun j => if i = j then 1 else 0

theorem dot_unit (a : Fin k → ℕ) (i : Fin k) : dot a (unitRow i) = a i := by
  simp [dot, unitRow, ite_mul]

/-- Complete a system to one separating all tuples by adding coordinate rows. -/
theorem free_coords {d : ℕ} (v : Fin d → Row k) (hi : LinearIndependent ℚ v) :
    d ≤ k ∧ ∃ s : Support k, s.card = k - d ∧
      ∀ a b, (∀ i, dot a (v i) = dot b (v i)) → (∀ j ∈ s, a j = b j) → a = b := by
  have hdk : d ≤ k := by simpa [Row, finrank_pi] using hi.fintype_card_le_finrank
  refine ⟨hdk, ?_⟩
  by_cases sep : ∀ a b, (∀ i, dot a (v i) = dot b (v i)) → a = b
  · obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Support k))
      (show k - d ≤ _ by simp)
    exact ⟨s,hs,fun a b h _ => sep a b h⟩
  push Not at sep
  obtain ⟨a,b,h,ne⟩ := sep
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := Function.ne_iff.mp ne
  have hn : unitRow j ∉ Submodule.span ℚ (Set.range v) := by
    intro hw
    apply hj
    simpa [dot_unit] using dot_span h hw
  have hl : d < k := by
    by_contra! le
    rw [hi.span_eq_top_of_card_eq_finrank' (by simp [Row, le_antisymm le hdk])] at hn
    exact hn trivial
  obtain ⟨_,s,hs,hs'⟩ := free_coords (d := d+1) (Fin.cons (unitRow j) v) (hi.finCons hn)
  obtain ⟨t,ht,_,ht'⟩ := exists_subsuperset_card_eq (subset_univ (insert j s))
    (show (insert j s).card ≤ k - d by have := card_insert_le j s; omega)
    (by simp)
  refine ⟨t, ht', fun a b he he' => hs' a b ?_ ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp [dot_unit, he' j (ht (mem_insert_self j s))]
    | succ i => simpa using he i
  · exact fun i hi => he' i (ht (mem_insert_of_mem hi))
termination_by k - d

def ind (u : Support k) (j : Fin k) : ℤ := if j ∈ u then 1 else 0
def relVec (r : Rel k N) (j : Fin k) :=
  ind r.1 j - (2:ℤ)^(r.2.2.val + 1) * ind r.2.1 j
def liftRow (r : Rel k N) : Row k := fun j => relVec r j
def sumRow (u : Support k) : Row k := fun j => ind u j

theorem dot_sum (a : Fin k → ℕ) (u : Support k) : dot a (sumRow u) = val a u := by
  simp [dot, sumRow, ind, ite_mul, sum_ite_mem, val]

theorem dot_rel {a : Fin k → ℕ} {r : Rel k N} (hr : Holds a r) : dot a (liftRow r) = 0 := by
  have he : dot a (sumRow r.1) = (2:ℚ)^(r.2.2.val+1) * dot a (sumRow r.2.1) := by
    rw [dot_sum, dot_sum]
    exact_mod_cast hr.1
  unfold dot sumRow at he
  simp only [dot, liftRow, relVec, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  exact sub_eq_zero.mpr he

theorem full_rank {b : Fin d → Rel k N} {u : Support k} {a : Fin k → ℕ}
    (hb : LinearIndependent F (fun i => bin (b i).1))
    (hh : ∀ i, Holds a (b i)) (hu : 0 < val a u) :
    LinearIndependent ℚ (Fin.cons (sumRow u) (fun i => liftRow (b i))) := by
  have hl : LinearIndependent ℚ (fun i => liftRow (b i)) := by
    apply lift_independent (fun i => relVec (b i))
    have he : (fun i j => (relVec (b i) j : F)) = fun i => bin (b i).1 := by
      ext i j
      simp [relVec, ind, bin, show (2:F) = 0 by decide, pow_succ]
    rwa [he]
  apply hl.finCons
  intro hs
  have he := dot_span (a := a) (b := fun _ => 0) (v := fun i => liftRow (b i))
    (fun i => (dot_rel (hh i)).trans (by simp [dot])) hs
  simp [dot_sum, val] at he
  apply hu.ne'
  unfold val
  exact_mod_cast he

theorem rank_lt {a : Fin k → ℕ} (hk : 0 < k) (ha : Good N a) : rk N a < k := by
  obtain ⟨b,hh,hb⟩ := basis_rel (N := N) (a := a) rfl
  have he := (free_coords _ (full_rank hb hh (ha.bounds univ
    ⟨⟨0,hk⟩,mem_univ _⟩).1)).1
  exact he

#print axioms dot_span
#print axioms dot_unit
#print axioms free_coords
#print axioms dot_sum
#print axioms dot_rel
#print axioms full_rank
#print axioms rank_lt
end FolkLower
