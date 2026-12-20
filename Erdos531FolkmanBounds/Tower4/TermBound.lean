module

public import Erdos531FolkmanBounds.Tower4.TopShift

/-! REPORT7 §7 lines 346–361. Sum the pointwise comparison over bases,
then remove the independent perturbations. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
variable {m k n D h : ℕ} {P : Prog} {R : Fin m → Prog} {χ : ℕ → Bool} {c : Bool}

theorem term_arithmetic (hk : 2 ≤ k) (mk : m+1 ≤ k) {x y : ℝ}
    (a : -(4*k*epsilon k) ≤ u k k*y + (3*u k k^3 + u k k*csError k))
    (b : y ≤ x + (↑(m+1:ℕ):ℝ)*(2*epsilon k)) : -(8*csError k) ≤ x := by
  have p := u_pos hk k
  have e := epsilon_pos hk
  have t : (↑(m+1:ℕ):ℝ) ≤ k := by exact_mod_cast mk
  have q := mul_le_mul_of_nonneg_right t e.le
  have z := eps_scale hk
  have r := mul_le_mul_of_nonneg_left (u_error hk) p.le
  have l : u k k^3 ≤ u k k^2 := pow_le_pow_of_le_one p.le (u_unit hk k) (by decide)
  have low : -(5*csError k) ≤ y := by
    apply le_of_mul_le_mul_left _ p
    linarith [show 0 ≤ (k:ℝ)*epsilon k by positivity]
  have d := pow_le_pow_of_le_one p.le (u_unit hk k) (by decide : 1 ≤ 3)
  rw [pow_one] at d
  linarith [u_error hk]

theorem Layout.term (a : Layout k D h R P) (no : NoRise k n h χ c P)
    {I : Subsets (m+1)} (top : Fin.last m ∈ I) {G : Subsets (m+1) → ℕ → ℝ}
    (b : GoodFactors I G) :
    -(8*csError k) ≤ joint (stack R P) (forms I (center P (colourInd n χ c)) G) := by
  let g := colourInd n χ c
  let F := forms I (center P g) G
  have e := a.signed_lower top g (colour_abs _ _ _)
  have le := avg_mono (s := domain (stack R P))
    (fun x _ => term_local (I := I) ⟨_,top⟩ a.hk a.dim a.hh a.hd a.div a.fit no b
      (values (stack R P) x))
  rw [avg_add,avg_const (domain_nonempty _),avg_mul] at le
  have hh : 0 < h := lt_of_lt_of_le (by positivity) a.hh
  have u := perturb_le (stack R P) F (term_bound I P n χ c b) hh a.nested a.room
  exact term_arithmetic a.hk a.dim (e.trans le) u
#print axioms Layout.term
end Folk
