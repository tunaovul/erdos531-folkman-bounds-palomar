module

public import Erdos531FolkmanBounds.Lower.Construction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Finset Module
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N d : ℕ} {a : Fin k → ℕ}
abbrev F := ZMod 2
def bin (u : Support k) : Fin k → F := fun i => if i ∈ u then 1 else 0
abbrev Rel (k N : ℕ) := Support k × Support k × Fin (Nat.log 2 N)
def Holds (a : Fin k → ℕ) (r : Rel k N) :=
  val a r.1 = 2 ^ (r.2.2.val + 1) * val a r.2.1 ∧ r.2.1.Nonempty
def rows (N : ℕ) (a : Fin k → ℕ) (r : {r : Rel k N // Holds a r}) := bin r.val.1
def space (N : ℕ) (a : Fin k → ℕ) := Submodule.span F (Set.range (rows N a))
def rk (N : ℕ) (a : Fin k → ℕ) := finrank F (space N a)

theorem bin_inj : Function.Injective (@bin k) := by
  intro s t h
  ext i
  have := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [bin]

theorem mark (ha : Good N a) {u v : Support k} (hu : u.Nonempty) (hv : v.Nonempty)
    (hp : part (val a u) = part (val a v)) (hl : level (val a v) < level (val a u)) :
    bin u ∈ space N a := by
  have he := level_le (ha.bounds u hu).1 (ha.bounds u hu).2
  let r : Rel k N := (u,v,⟨level (val a u) - level (val a v) - 1, by omega⟩)
  have hr : Holds a r := by
    refine ⟨?_, hv⟩
    change val a u = 2 ^ (level (val a u) - level (val a v) - 1 + 1) * val a v
    conv_rhs => rhs; rw [← decompose (val a v)]
    rw [← mul_assoc, ← pow_add, ← hp]
    rw [show level (val a u) - level (val a v) - 1 + 1 + level (val a v) =
      level (val a u) by omega, decompose]
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨r,hr⟩,rfl⟩ : bin u ∈ Set.range (rows N a))

/-- (1) in additive form. Count the empty support with the discarded supports. -/
theorem rank_bound (ha : Good N a) :
    2^k ≤ (bits (sums a)).card + 2^(rk N a) := by
  let P := fun u => bin u ∈ space N a
  have h1 : (univ.filter P).card ≤ 2^(rk N a) := by
    let f : (univ.filter P) → space N a := fun u => ⟨bin u, (mem_filter.mp u.2).2⟩
    have hf : Function.Injective f := fun _ _ e => Subtype.ext (bin_inj (congrArg Subtype.val e))
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := F), ZMod.card] at hc
    exact hc
  have ne (u : Support k) (h : ¬P u) : u.Nonempty := by
    by_contra! he
    exact h (by simp [P, he, show bin (∅ : Support k) = 0 by ext; simp [bin]])
  have h2 : (univ.filter fun u => ¬P u).card ≤ (bits (sums a)).card := by
    apply card_le_card_of_injOn (fun u => part (val a u))
    · intro u hu
      exact mem_image_of_mem part (mem_image_of_mem (val a)
        (mem_supports.mpr (ne _ (mem_filter.mp hu).2)))
    intro u hu v hv e
    have h := (mem_filter.mp hu).2
    have g := (mem_filter.mp hv).2
    rcases lt_trichotomy (level (val a u)) (level (val a v)) with l|l|l
    · exact (g (mark ha (ne v g) (ne u h) e.symm l)).elim
    · apply ha.diss
      exact (decompose _).symm.trans ((congrArg₂ (· * ·) (congrArg (2 ^ ·) l) e).trans (decompose _))
    · exact (h (mark ha (ne u h) (ne v g) e l)).elim
  have he := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at he
  omega

theorem basis_rel (hr : rk N a = d) :
    ∃ b : Fin d → Rel k N, (∀ i, Holds a (b i)) ∧
      LinearIndependent F (fun i => bin (b i).1) := by
  obtain ⟨ι, b, hb, hs, hi⟩ := exists_linearIndependent' F (rows N a)
  let := Fintype.ofInjective b hb
  have he : Fintype.card ι = d := by rw [← finrank_span_eq_card hi, hs]; exact hr
  let e := (Fintype.equivFinOfCardEq he).symm
  exact ⟨fun i => (b (e i)).val, fun i => (b (e i)).property, hi.comp e e.injective⟩

/-- Independence lifts from mod 2 to the rationals by infinite descent on any
nonzero integer coefficient after clearing denominators. -/
theorem lift_independent (v : Fin d → Fin k → ℤ)
    (h : LinearIndependent F (fun i j => (v i j : F))) :
    LinearIndependent ℚ (fun i j => (v i j : ℚ)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg i
  have he : ∀ j, ∑ l, g l * v l j = 0 := by
    intro j
    have he := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at he
    simp only [zsmul_eq_mul] at he
    exact_mod_cast he
  clear hg
  generalize hn : (g i).natAbs = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    have heven : ∀ l, (2 : ℤ) ∣ g l := by
      have h0 := Fintype.linearIndependent_iff.mp h (fun l => (g l : F)) (by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simpa using congrArg (fun z : ℤ => (z : F)) (he j))
      intro l
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h0 l)
    choose f hf using heven
    by_contra hne
    have hfi := hf i
    have ht : (f i).natAbs < n := by omega
    have hz := ih _ ht f (by
      intro j
      have hh := he j
      simp_rw [hf, mul_assoc, ← mul_sum] at hh
      omega) rfl
    omega

#print axioms bin_inj
#print axioms mark
#print axioms rank_bound
#print axioms basis_rel
#print axioms lift_independent
end FolkLower
