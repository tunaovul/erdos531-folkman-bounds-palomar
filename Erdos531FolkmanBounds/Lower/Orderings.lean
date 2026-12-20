module

public import Erdos531FolkmanBounds.Lower.Weights
public import Mathlib.Data.Fintype.Perm

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N d q n : ℕ} {I : Type*}

theorem Good.inj {a : Tuple k} (ha : Good N a) : Function.Injective a := by
  intro i j he
  have e : val a {i} = val a {j} := by simpa [val] using he
  simpa using ha.diss e

theorem perm_val (a : Tuple k) (e : Equiv.Perm (Fin k)) (u : Support k) :
    val (a ∘ e) u = val a (u.map e.toEmbedding) := by simp [val]

theorem Good.perm {a : Tuple k} (ha : Good N a) (e : Equiv.Perm (Fin k)) :
    Good N (a ∘ e) where
  pos i := ha.pos _
  total := by rw [perm_val, map_univ_equiv]; exact ha.total
  diss := by
    intro u v he
    rw [perm_val, perm_val] at he
    exact map_inj.mp (ha.diss he)

theorem perm_sums (a : Tuple k) (e : Equiv.Perm (Fin k)) : sums (a ∘ e) = sums a := by
  have sub (a : Tuple k) (e : Equiv.Perm (Fin k)) : sums (a ∘ e) ⊆ sums a := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    rw [perm_val]
    exact mem_image_of_mem _ (mem_supports.mpr (map_nonempty.mpr (mem_supports.mp hu)))
  exact Subset.antisymm (sub a e) (by simpa [Function.comp_def] using sub (a ∘ e) e.symm)

theorem perm_rank (N : ℕ) (a : Tuple k) (e : Equiv.Perm (Fin k)) :
    rk N (a ∘ e) = rk N a := by
  have sub (a : Tuple k) (e : Equiv.Perm (Fin k)) : rk N (a ∘ e) ≤ rk N a := by
    let f := LinearMap.funLeft F F e
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le f (space N a))
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨u,v,j⟩,hr⟩,rfl⟩
    let r : Rel k N := (u.map e.toEmbedding,v.map e.toEmbedding,j)
    have hh : Holds a r := by
      simpa [Holds,r,perm_val] using hr
    refine ⟨bin r.1, Submodule.subset_span (Set.mem_range.mpr ⟨⟨r,hh⟩,rfl⟩), ?_⟩
    change (bin r.1 ∘ e) = bin u
    ext i
    simp [bin,r]
  exact le_antisymm (sub a e) (by simpa [Function.comp_def] using sub (a ∘ e) e.symm)

/-- One representative per generator set. -/
def Distinct (a : I → Tuple k) : Prop :=
  ∀ i j, ∀ e f : Equiv.Perm (Fin k), a i ∘ e = a j ∘ f → i = j

def expand (a : I → Tuple k) (B : Finset I) : Family k :=
  (B ×ˢ univ).image fun z : I × Equiv.Perm (Fin k) => a z.1 ∘ z.2

variable {a : I → Tuple k} {B : Finset I}

theorem expand_sum (a : I → Tuple k) (B : Finset I)
    (ha : ∀ i, Good N (a i)) (hd : Distinct a) (w : Finset ℕ → ℕ) :
    ∑ b ∈ expand a B, w (sums b) = k.factorial * ∑ i ∈ B, w (sums (a i)) := by
  have hi : Function.Injective (fun z : I × Equiv.Perm (Fin k) => a z.1 ∘ z.2) := by
    rintro ⟨i,e⟩ ⟨j,f⟩ he
    have hij := hd i j e f he
    subst j
    have hef : e = f := Equiv.Perm.ext fun l => (ha i).inj (congrFun he l)
    rw [hef]
  unfold expand
  rw [sum_image hi.injOn, sum_product, mul_sum]
  simp [perm_sums, Fintype.card_perm]

theorem expand_card (a : I → Tuple k) (B : Finset I)
    (ha : ∀ i, Good N (a i)) (hd : Distinct a) :
    (expand a B).card = k.factorial * B.card := by
  simpa using expand_sum a B ha hd (fun _ => 1)

theorem expanded (ha : ∀ i, Good N (a i)) (hq : ∀ i ∈ B, q ∈ bits (sums (a i))) :
    (∀ b ∈ expand a B, Good N b) ∧ (∀ b ∈ expand a B, q ∈ bits (sums b)) := by
  constructor
  · intro b h
    obtain ⟨⟨i,e⟩,_,rfl⟩ := mem_image.mp h
    exact (ha i).perm e
  · intro b h
    obtain ⟨⟨i,e⟩,hi,rfl⟩ := mem_image.mp h
    rw [perm_sums]
    exact hq i (mem_product.mp hi).1

/-- (2) with denominators cleared and the sharper binomial coefficient. -/
theorem count_rank_sets (ha : ∀ i, Good N (a i)) (hd : Distinct a)
    (hq : ∀ i ∈ B, q ∈ bits (sums (a i))) (hr : ∀ i ∈ B, rk N (a i) = d) :
    k.factorial * B.card ≤ M k N ^ d * (2^k * H N) * N.choose (k-1-d) := by
  rw [← expand_card a B ha hd]
  obtain ⟨hg,hb⟩ := expanded ha hq
  apply count_rank _ hg hb
  intro b h
  obtain ⟨⟨i,e⟩,hi,rfl⟩ := mem_image.mp h
  rw [perm_rank]
  exact hr i (mem_product.mp hi).1

/-- (3), multiplied through by k!(k−1)!. The term indexed by t has
support size t+1. This form avoids division by N. -/
theorem bernstein_sets {a : I → Tuple (n+1)} (ha : ∀ i, Good N (a i)) (hd : Distinct a)
    (hq : ∀ i ∈ B, q ∈ bits (sums (a i))) :
    n.factorial * ((n+1).factorial * B.card) ≤
      ∑ j ∈ range (H N) with 2^j*q ≤ N,
        ∑ t ∈ range (n+1), (n+1).choose (t+1) * term n N (2^j*q) t := by
  rw [← expand_card a B ha hd]
  obtain ⟨hg,hb⟩ := expanded ha hq
  let A := expand a B
  let P := fun (j : ℕ) (b : Tuple (n+1)) => 2^j*q ∈ sums b
  have hc : A.card ≤ ∑ j ∈ range (H N) with 2^j*q ≤ N, (A.filter (P j)).card := by
    apply cover A _ P _ _ (fun _ _ => le_rfl)
    intro b h
    obtain ⟨u,hu,j,hj,he,_,hl⟩ := witness (hg b h) (hb b h)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),hl⟩,
      mem_image.mpr ⟨u,mem_supports.mpr hu,he⟩⟩
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => bernstein _ (fun b h => hg b (mem_filter.mp h).1)
    (fun b h => (mem_filter.mp h).2)

/-- (4) with denominators cleared. This also bounds families of unrestricted rank. -/
theorem count_bit_sets {a : I → Tuple (n+1)} (ha : ∀ i, Good N (a i)) (hd : Distinct a)
    (hq : ∀ i ∈ B, q ∈ bits (sums (a i))) :
    n.factorial * ((n+1).factorial * B.card) ≤
      (middle (n+1) * (Nat.log 2 (n+1)+3) + (n+1)*H N)*N^n := by
  rw [← expand_card a B ha hd]
  obtain ⟨hg,hb⟩ := expanded ha hq
  exact count_bit _ hg hb (t := H (n+1)) ((Nat.le_succ n).trans
    (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le)

/-- Per-bit weight budget, already scaled for the local lemma. -/
theorem budget (hk : 10 ≤ k) (h : Fits k N) (hp : Large k N)
    (ha : ∀ i, Good N (a i)) (hd : Distinct a) (hq : ∀ i ∈ B, q ∈ bits (sums (a i))) :
    2^k * (11 * ∑ i ∈ B, weight k (sums (a i))) ≤ 2^(2^k) := by
  obtain ⟨hg,hb⟩ := expanded ha hq
  have hw := ordered hk h hp _ hg hb
  rw [expand_sum a B ha hd] at hw
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k-1)))
  unfold Fits at h
  linarith only [Nat.mul_le_mul_left (2^k) hw,h]

#print axioms Good.inj
#print axioms perm_val
#print axioms Good.perm
#print axioms perm_sums
#print axioms perm_rank
#print axioms expand_sum
#print axioms expand_card
#print axioms expanded
#print axioms count_rank_sets
#print axioms bernstein_sets
#print axioms count_bit_sets
#print axioms budget
end FolkLower
