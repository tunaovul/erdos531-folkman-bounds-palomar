module

public import Erdos531FolkmanBounds.Tower4.TermBound

/-! REPORT7 §7 lines 344–346. Express successful probability as an
average of the product of all nonempty colour indicators. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk
variable {m : ℕ}

def payload (g : ℕ → ℝ) (α : ℝ) (V : Finset (Subsets m)) (I : Subsets m) (z : ℕ) :=
  if I ∈ V then α else if I = ∅ then 1 else g z
def systemProd (F : Subsets m → ℕ → ℝ) (x : Fin m → ℕ) :=
  ∏ I, F I (∑ i ∈ I, x i)
def sumsProd (g : ℕ → ℝ) (x : Fin m → ℕ) := systemProd (payload g 0 ∅) x
def rate (R : Fin m → Prog) (g : ℕ → ℝ) := joint R (sumsProd g)

theorem sumsProd_iff (n : ℕ) (χ : ℕ → Bool) (c : Bool) (x : Fin m → ℕ) (p : ∀ i, 0 < x i) :
    sumsProd (colourInd n χ c) x = if ∀ I : Subsets m, I.Nonempty →
      (∑ i ∈ I, x i) ≤ n ∧ χ (∑ i ∈ I, x i) = c then 1 else 0 := by
  rw [sumsProd,systemProd]
  split
  · next good =>
    apply prod_eq_one
    intro I _
    by_cases h : I = ∅
    · simp [payload,h]
    have mI := nonempty_iff_ne_empty.mpr h
    have a := good I mI
    have q : 1 ≤ ∑ i ∈ I, x i := sum_pos (fun i _ => p i) mI
    simp [payload,h,colourInd,mem_Icc,a,q]
  next bad =>
    push Not at bad
    obtain ⟨I,h,t⟩ := bad
    apply prod_eq_zero (mem_univ I)
    simp [payload,h.ne_empty,colourInd,mem_Icc]
    grind

theorem rate_eq (P : Fin m → Prog) (n : ℕ) (χ : ℕ → Bool) (c : Bool) :
    rate P (colourInd n χ c) =
      ((successes P n χ c).card:ℝ) / (domain P).card := by
  unfold rate joint avg
  have e (x : Fin m → ℕ) := sumsProd_iff n χ c (values P x) (fun i => (P i).positive _)
  simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem rate_iff {k : ℕ} (hk : 2 ≤ k) (P : Fin m → Prog) (n : ℕ) (χ : ℕ → Bool) (c : Bool) :
    prob k m ≤ rate P (colourInd n χ c) ↔
      (∏ i, (P i).len) ≤ invP k m * (successes P n χ c).card := by
  have h := invP_pos hk m
  have p := card_pos.mpr (domain_nonempty P)
  rw [rate_eq,prob,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    domain_card,mul_comm (↑(successes P n χ c).card : ℝ)]
  norm_cast

def tops (m : ℕ) := (univ : Finset (Subsets (m+1))).filter fun I => Fin.last m ∈ I
theorem mem_tops (I : Subsets (m+1)) : I ∈ tops m ↔ Fin.last m ∈ I := by simp [tops]

theorem tops_card (m : ℕ) : (tops m).card = 2^m := by
  let s := (univ : Subsets (m+1)).erase (Fin.last m)
  have e : tops m = s.powerset.image (insert (Fin.last m)) := by
    ext I
    rw [mem_tops,mem_image]
    constructor
    · intro h
      refine ⟨I.erase (Fin.last m),mem_powerset.mpr (fun i a =>
        mem_erase.mpr ⟨(mem_erase.mp a).1,mem_univ i⟩),insert_erase h⟩
    rintro ⟨T,_,rfl⟩
    exact mem_insert_self _ _
  have inj : Set.InjOn (fun S : Subsets (m+1) => insert (Fin.last m) S) (s.powerset : Set (Subsets (m+1))) := by
    intro A ma B mb eq
    have a : Fin.last m ∉ A := fun h => (mem_erase.mp (mem_powerset.mp ma h)).1 rfl
    have b : Fin.last m ∉ B := fun h => (mem_erase.mp (mem_powerset.mp mb h)).1 rfl
    simpa only [erase_insert a,erase_insert b] using congrArg (fun C => erase C (Fin.last m)) eq
  rw [e,card_image_of_injOn inj,card_powerset]
  simp [s]
#print axioms rate_iff
#print axioms tops_card
end Folk
