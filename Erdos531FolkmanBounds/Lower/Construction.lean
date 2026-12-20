module

public import Erdos531FolkmanBounds.Lower.LocalLemma
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

open Finset LocalLemma
open scoped Classical
noncomputable section
namespace FolkLower
variable {k N : ℕ} {J : Type*}

def part (n : ℕ) := ordCompl[2] n
def level (n : ℕ) := n.factorization 2

theorem decompose (n : ℕ) : 2 ^ level n * part n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

theorem level_le {n : ℕ} (hn : 0 < n) (hl : n ≤ N) : level n ≤ Nat.log 2 N :=
  Nat.le_log_of_pow_le Nat.one_lt_two ((Nat.ordProj_le 2 hn.ne').trans hl)

def color (X : ℕ → Bool) (n : ℕ) : Bool :=
  if level n % 2 = 0 then X (part n) else !X (part n)

theorem doubling (X : ℕ → Bool) (n : ℕ) (hn : 0 < n) :
    color X (2*n) ≠ color X n := by
  have hl : level (2*n) = 1 + level n := by
    simp [level, Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne', Nat.prime_two.factorization]
  have hp : part (2*n) = part n := by
    unfold part
    rw [Nat.ordCompl_mul]
    simp [Nat.prime_two.factorization]
  unfold color
  rw [hp, hl]
  split <;> split <;> first | omega | simp [Ne, eq_comm]

abbrev Support (k : ℕ) := Finset (Fin k)
def supports (k : ℕ) : Finset (Support k) := univ.erase ∅
def val (a : Fin k → ℕ) (u : Support k) := ∑ i ∈ u, a i
def sums (a : Fin k → ℕ) := (supports k).image (val a)
def bits (R : Finset ℕ) := R.image part

@[simp] theorem mem_supports {u : Support k} : u ∈ supports k ↔ u.Nonempty := by
  simp [supports, nonempty_iff_ne_empty]

theorem supports_card (k : ℕ) : (supports k).card = 2^k - 1 := by
  simp [supports, Fintype.card_finset]

structure Good (N : ℕ) (a : Fin k → ℕ) : Prop where
  pos : ∀ i, 0 < a i
  total : val a univ ≤ N
  diss : Function.Injective (val a)

theorem Good.bounds {a : Fin k → ℕ} (ha : Good N a) (u : Support k) (hu : u.Nonempty) :
    0 < val a u ∧ val a u ≤ N :=
  ⟨sum_pos (fun i _ => ha.pos i) hu, (sum_le_sum_of_subset (subset_univ _)).trans ha.total⟩

theorem dissociated {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) (X : ℕ → Bool) (c : Bool)
    (hc : ∀ u : Support k, u.Nonempty → color X (val a u) = c) :
    Function.Injective (val a) := by
  intro u v he
  let U := u \ v
  let V := v \ u
  have e : val a U = val a V := by
    have h1 := sum_sdiff (f := a) (inter_subset_left (s₁ := u) (s₂ := v))
    have h2 := sum_sdiff (f := a) (inter_subset_right (s₁ := u) (s₂ := v))
    have eu : u \ (u ∩ v) = U := by ext; simp [U]
    have ev : v \ (u ∩ v) = V := by ext; simp [V]
    rw [eu] at h1
    rw [ev] at h2
    unfold val at *
    omega
  by_cases h : 0 < val a U
  · have hu : U.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro he'; simp [he', val] at h)
    have hd : Disjoint U V := by
      exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    have ee : val a (U ∪ V) = 2 * val a U := by
      unfold val at *
      rw [sum_union hd, ← e, two_mul]
    have he' := hc _ (hu.mono (subset_union_left (s₂ := V)))
    rw [ee] at he'
    exact (doubling X _ h (he'.trans (hc U hu).symm)).elim
  · apply Subset.antisymm
    · by_contra he'
      exact h (sum_pos (fun i _ => ha i) (sdiff_nonempty.mpr he'))
    · by_contra he'
      exact h (e.symm ▸ (show 0 < val a V from sum_pos (fun i _ => ha i) (sdiff_nonempty.mpr he')))

def bad (key : ℕ → J) (R : Finset ℕ) (x : J → Bool) :=
  ∃ c, ∀ n ∈ R, color (x ∘ key) n = c

theorem bad_dep [DecidableEq J] (key : ℕ → J) (R : Finset ℕ) :
    Depends ((bits R).image key) (bad key R) := by
  intro a b hab
  apply exists_congr
  intro c
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  simp [color, hab _ (mem_image_of_mem key (mem_image_of_mem part hn))]

/-- Record the common colour and overwrite the forced bits by arbitrary fresh bits. -/
theorem bad_bound [Fintype J] [DecidableEq J] (key : ℕ → J) (R : Finset ℕ) :
    (event (bad key R)).card * 2^((bits R).image key).card ≤ 2 * Fintype.card (J → Bool) := by
  let S := (bits R).image key
  let E := event (bad key R)
  have h (x : E) : bad key R x := (mem_filter.mp x.2).2
  let f : E × (S → Bool) → Bool × (J → Bool) := fun z =>
    (Classical.choose (h z.1), fun j => if hj : j ∈ S then z.2 ⟨j,hj⟩ else z.1.val j)
  have hf : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have hc : Classical.choose (h x) = Classical.choose (h y) := congrArg Prod.fst he
    have he' := congrArg Prod.snd he
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hj : j ∈ S
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
        have eq := ((Classical.choose_spec (h x) n hn).trans hc).trans
          (Classical.choose_spec (h y) n hn).symm
        simp only [color, Function.comp_apply] at eq
        split at eq <;> simpa using eq
      · simpa [f, hj] using congrFun he' j
    · funext j
      simpa [f, j.2] using congrFun he' j.val
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, E, S]
    using Fintype.card_le_of_injective f hf

#print axioms decompose
#print axioms level_le
#print axioms doubling
#print axioms mem_supports
#print axioms supports_card
#print axioms Good.bounds
#print axioms dissociated
#print axioms bad_dep
#print axioms bad_bound
end FolkLower
