module

public import Erdos531FolkmanBounds.Lower.Compositions

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N n q d y : ℕ}

theorem cover {ι : Type*} (A : Family k) (s : Finset ι) (p : ι → Tuple k → Prop) [∀ i, DecidablePred (p i)]
    (f : ι → ℕ) (h : ∀ a ∈ A, ∃ i ∈ s, p i a)
    (g : ∀ i ∈ s, (A.filter (p i)).card ≤ f i) :
    A.card ≤ ∑ i ∈ s, f i := by
  have hs : A ⊆ s.biUnion fun i => A.filter (p i) := by
    intro a ha
    obtain ⟨i,hi,he⟩ := h a ha
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,he⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum g))

theorem witness {a : Tuple k} (ha : Good N a) (hq : q ∈ bits (sums a)) :
    ∃ u : Support k, u.Nonempty ∧ ∃ h ≤ Nat.log 2 N,
      val a u = 2^h * q ∧ 0 < q ∧ 2^h * q ≤ N := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  have hn := mem_supports.mp hu
  obtain ⟨hp,hl⟩ := ha.bounds u hn
  exact ⟨u,hn,level _,level_le hp hl,(decompose _).symm,
    Nat.ordCompl_pos 2 hp.ne', (decompose _).le.trans hl⟩

def H (N : ℕ) := Nat.log 2 N + 1
def M (k N : ℕ) := 2^k * (2^k * Nat.log 2 N)

/-- (2), before dividing by the number of permutations. -/
theorem count_rank (A : Family k) (ha : ∀ a ∈ A, Good N a)
    (hq : ∀ a ∈ A, q ∈ bits (sums a)) (hr : ∀ a ∈ A, rk N a = d) :
    A.card ≤ (M k N ^ d * (2^k * H N)) * N.choose (k-1-d) := by
  let I := (Fin d → Rel k N) × Support k × Fin (H N)
  let P := fun (z : I) (a : Tuple k) =>
    LinearIndependent F (fun i => bin (z.1 i).1) ∧ (∀ i, Holds a (z.1 i)) ∧
    z.2.1.Nonempty ∧ val a z.2.1 = 2^z.2.2.val * q
  have h : ∀ a ∈ A, ∃ z ∈ (univ : Finset I), P z a := by
    intro a h
    obtain ⟨b,hb,hi⟩ := basis_rel (hr a h)
    obtain ⟨u,hu,j,hj,he,_⟩ := witness (ha a h) (hq a h)
    exact ⟨(b,u,⟨j,Nat.lt_succ_of_le hj⟩),mem_univ _,hi,hb,hu,he⟩
  have g (z : I) (_ : z ∈ univ) : (A.filter (P z)).card ≤ N.choose (k-1-d) := by
    by_cases hn : (A.filter (P z)).Nonempty
    · obtain ⟨a,h⟩ := hn
      obtain ⟨h,hi,hh,hu,_⟩ := mem_filter.mp h
      have hl := full_rank hi hh ((ha a h).bounds _ hu).1
      obtain ⟨_,s,hs,hsep⟩ := free_coords _ hl
      rw [show k-1-d = s.card by omega]
      apply count_free _ s (fun a h => ha a (mem_filter.mp h).1)
      intro a h b g
      obtain ⟨_,_,h1,_,h2⟩ := mem_filter.mp h
      obtain ⟨_,_,h3,_,h4⟩ := mem_filter.mp g
      apply hsep
      intro i
      cases i using Fin.cases with
      | zero => simp [dot_sum, h2, h4]
      | succ i => simp [dot_rel (h1 i), dot_rel (h3 i)]
    · simp [not_nonempty_iff_eq_empty.mp hn]
  simpa [I, Rel, Fintype.card_fun, Fintype.card_finset, M] using
    cover A univ P (fun _ => N.choose (k-1-d)) h g

/-- The composition count used in (3), grouped by support size t+1. -/
theorem count_at (A : Family (n+1)) (ha : ∀ a ∈ A, Good N a)
    (hy : ∀ a ∈ A, y ∈ sums a) :
    A.card ≤ ∑ t ∈ range (n+1), (n+1).choose (t+1) *
      ((y-1).choose t * (N-y).choose (n-t)) := by
  let P := fun (t : ℕ) (a : Tuple (n+1)) =>
    ∃ u ∈ (univ : Support (n+1)).powersetCard (t+1), val a u = y
  apply cover A _ P
  · intro a h
    obtain ⟨u,hu,he⟩ := mem_image.mp (hy a h)
    have hp := card_pos.mpr (mem_supports.mp hu)
    have hl : u.card ≤ n+1 := by simpa using card_le_univ u
    exact ⟨u.card-1,mem_range.mpr (by omega),u,
      mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,he⟩
  intro t ht
  let B := A.filter (P t)
  have h (a) (ha : a ∈ B) := (mem_filter.mp ha).2
  have g (u) (hu : u ∈ (univ : Support (n+1)).powersetCard (t+1)) :
      (B.filter fun a => val a u = y).card ≤ (y-1).choose t * (N-y).choose (n-t) := by
    have he := (mem_powersetCard.mp hu).2
    have hn := card_pos.mp (show 0 < u.card by omega)
    simpa [he] using count_split (y := y) (N := N) (B.filter fun a => val a u = y) u hn
      (fun a h => ha a (mem_filter.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_filter.mp h).2)
  simpa using cover B (univ.powersetCard (t+1)) (fun u a => val a u = y)
    (fun _ => (y-1).choose t * (N-y).choose (n-t)) h g

#print axioms cover
#print axioms witness
#print axioms count_rank
#print axioms count_at
end FolkLower
