module

public import Erdos531FolkmanBounds.Tower4.NoRise

/-! REPORT7 §7 lines 346–361. A single telescoping term at a fixed
base, with the corresponding balanced target and short average. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {s n k h D : ℕ} {P : Prog} {χ : ℕ → Bool} {c : Bool}
def center (P : Prog) (g : ℕ → ℝ) (i : ℕ) := g i - P.avgOn g

def target (I : Subsets s) (P : Prog) (g : ℕ → ℝ) (D h : ℕ) (x : Fin s → ℕ) :=
  balanced g (P.avgOn g) D (∑ i ∈ I, x i) (spanLen I h)
def signed (I : Subsets s) (P : Prog) (g : ℕ → ℝ) (D h : ℕ) (x : Fin s → ℕ) :=
  avg (Icc 1 (spanLen I h)) (target I P g D h x)

def GoodFactors (I : Subsets s) (G : Subsets s → ℕ → ℝ) :=
  ∀ J ∈ univ.erase I, ∀ z, |G J z| ≤ 1

theorem term_bound (I : Subsets s) (P : Prog) (n : ℕ) (χ : ℕ → Bool) (c : Bool)
    {G : Subsets s → ℕ → ℝ} (b : GoodFactors I G) (x : Fin s → ℕ) :
    |forms I (center P (colourInd n χ c)) G x| ≤ 1 := by
  have a := P.bounds n χ c
  rw [forms,abs_mul,abs_prod]
  refine (mul_le_of_le_one_left (prod_nonneg (fun _ _ => abs_nonneg _)) ?_).trans
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun J m => b J m _))
  rw [center,abs_le]
  have t := colour_bounds n χ c (∑ i ∈ I, x i)
  constructor <;> linarith

theorem term_at {I : Subsets s} (a : I.Nonempty) (P : Prog) (g : ℕ → ℝ)
    (G : Subsets s → ℕ → ℝ) (D h : ℕ) (x : Fin s → ℕ) :
    perturb D h (forms I (center P g) G) x =
    avg (cart (Icc 1 h) s) (forms I (target I P g D h x)
      (fun J j => G J ((∑ i ∈ J, x i) + D*j))) := by
  apply avg_congr
  intro t ht
  have e (J : Subsets s) : (∑ i ∈ J, (x + fun j => D*t j) i) =
      (∑ i ∈ J, x i) + D*(∑ i ∈ J, t i) := by
    simp [sum_add_distrib,mul_sum]
  simp only [forms,e,target,balanced,ite_eq_left (span_mem a ht),center]

theorem term_local {I : Subsets s} (a : I.Nonempty) (hk : 2 ≤ k) (sk : s ≤ k)
    (hh : 2^bigB k ≤ h) (hd : 0 < D) (div : P.step ∣ D)
    (fit : 2*(D:ℝ)*(k*h:ℝ) ≤ epsilon k*P.vol) (no : NoRise k n h χ c P)
    {G : Subsets s → ℕ → ℝ} (b : GoodFactors I G) (x : Fin s → ℕ) :
    signed I P (colourInd n χ c) D h x ≤
      u k k * perturb D h (forms I (center P (colourInd n χ c)) G) x +
        (3*u k k^3 + u k k*csError k) := by
  let g := colourInd n χ c
  let H := spanLen I h
  let t := target I P g D h x
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hh
  have lo := (span_range a h).1
  have hi : H ≤ k*h := (span_range a h).2.trans (Nat.mul_le_mul_right _ sk)
  have cost : 2*(D:ℝ)*H ≤ epsilon k*P.vol := by
    apply le_trans _ fit
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
  have low : LowParts k H t := no.low hk hh lo hd div cost _
  have supp := balanced_support g (P.avgOn g) D (∑ i ∈ I, x i) H
  apply low_comparison hk (hh.trans lo) (balanced_bound P n χ c D _ H) supp low
  · exact le_avg (pert_positive s hp) fun _ _ => (abs_le.mp (term_bound I P n χ c b _)).1
  intro uni
  rw [term_at a]
  exact (abs_le.mp (short_cs hk sk a hp (fun J j => G J ((∑ i ∈ J, x i) + D*j))
    (fun J m _ => b J m _) supp uni)).1

#print axioms term_local
end Folk
