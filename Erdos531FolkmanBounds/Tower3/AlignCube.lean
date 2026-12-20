module

public import Erdos531FolkmanBounds.Tower3.AlignWeyl

/-! The Fourier polynomial used in (4), before taking its norm squared. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align.Rec

variable {ι : Type} [Fintype ι] {R U N a : ℕ}

def lin (b : ι → ℤ) (θ : ι → Tor) : Tor := ∑ i, b i • θ i

theorem lin_sub (b c : ι → ℤ) (θ : ι → Tor) :
    lin (b-c) θ = lin b θ - lin c θ := by
  simp [lin,sub_smul,sum_sub_distrib]

theorem lin_scale (b : ι → ℤ) (θ : ι → Tor) (d : ℕ) :
    lin b (d • θ) = d • lin b θ := by
  simp only [lin,Pi.smul_apply,smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

def cube (ι : Type) [Fintype ι] (U R : ℕ) :=
  Fintype.piFinset fun _ : ι => Fintype.piFinset fun _ : Fin U => segment (R^4)

def project (x : ι → Fin U → ℤ) (i : ι) : ℤ := ∑ j, x i j

theorem project_mem (ur : U ≤ R) {x : ι → Fin U → ℤ} (hx : x ∈ cube ι U R)
    (i : ι) : 0 ≤ project x i ∧ project x i < ↑(R^5:ℕ) ∨ U = 0 := by
  by_cases hu : U = 0
  · exact Or.inr hu
  let := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hu)
  have h (j : Fin U) := mem_Ico.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hx i) j)
  refine Or.inl ⟨sum_nonneg fun j _ => (h j).1,?_⟩
  have e := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin U)) (fun j _ => (h j).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  apply e.trans_le
  rw [pow_succ' R 4]
  exact_mod_cast Nat.mul_le_mul_right (R^4) ur

theorem image_small (hu : 0 < U) (ur : U ≤ R) (dim : Fintype.card ι ≤ U) :
    ((cube ι U R).image project).card ≤ R^(5*U) := by
  let S := Fintype.piFinset fun _ : ι => segment (R^5)
  have sub : (cube ι U R).image project ⊆ S := by
    rintro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_Ico.mpr ((project_mem ur hx i).resolve_right hu.ne')
  apply (card_le_card sub).trans
  simp only [S,Fintype.card_piFinset,segment_card,prod_const,card_univ,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ dim)

theorem row_small (hu : 0 < U) (ur : U ≤ R) {x y : ι → Fin U → ℤ}
    (hx : x ∈ cube ι U R) (hy : y ∈ cube ι U R) (i : ι) :
    (project x i - project y i).natAbs ≤ R^5 := by
  have b := (project_mem ur hx i).resolve_right hu.ne'
  have c := (project_mem ur hy i).resolve_right hu.ne'
  omega

theorem cube_card (ι : Type) [Fintype ι] (U R : ℕ) :
    (cube ι U R).card = ∏ _i : ι, (R^4)^U := by simp [cube,Fintype.card_piFinset,segment_card]

theorem cube_fourier (θ : ι → Tor) (U R : ℕ) :
    ∑ x ∈ cube ι U R, phase (lin (project x) θ) = ∏ i, (geom (R^4) (θ i))^U := by
  let S := Fintype.piFinset fun _ : Fin U => segment (R^4)
  have one (i : ι) : (geom (R^4) (θ i))^U =
      ∑ x ∈ S, ∏ j, phase (x j • θ i) := by
    rw [← prod_univ_sum (fun _ : Fin U => segment (R^4)) (fun _ k => phase (k • θ i))]
    simp [geom]
  simp only [one,lin,project,sum_smul,phase_sum]
  exact (prod_univ_sum (fun _ : ι => S)
    (fun i x => ∏ j, phase (x j • θ i))).symm

theorem geom_far (hr : 0 < R) {a : Tor} (far : 1/(R:ℝ) < ‖a‖) :
    (R:ℝ)^3 * ‖geom (R^4) a‖ ≤ ↑(R^4:ℕ) := by
  have h := norm_sub_le (phase (((R^4:ℕ):ℤ) • a)) 1
  rw [← geom_diff,norm_mul,phase_norm,norm_one] at h
  have b : ‖a‖ * ‖geom (R^4) a‖ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left (phase_bounds a).1 (norm_nonneg (geom (R^4) a))]
  have e := (mul_le_mul_of_nonneg_right far.le (norm_nonneg _)).trans b
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,one_mul] at e
  rw [Nat.cast_pow,pow_succ (R:ℝ) 3]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem cube_far (hr : 0 < R) (θ : ι → Tor) (i : ι) (far : 1/(R:ℝ) < ‖θ i‖) :
    (R:ℝ)^(6*U) * ‖∑ x ∈ cube ι U R, phase (lin (project x) θ)‖^2 ≤
      ((cube ι U R).card:ℝ)^2 := by
  rw [cube_fourier,norm_prod,cube_card,Nat.cast_prod,
    show 6*U = 3*U*2 by ring,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_assoc,
    ← mul_prod_erase _ (fun _ : ι => (↑((R^4)^U:ℕ) : ℝ)) (mem_univ i)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [norm_pow,pow_mul,← mul_pow,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (geom_far hr far) _
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [norm_pow,Nat.cast_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (geom_le _ _) _

#print axioms lin_sub
#print axioms lin_scale
#print axioms project_mem
#print axioms image_small
#print axioms row_small
#print axioms cube_card
#print axioms cube_fourier
#print axioms geom_far
#print axioms cube_far
end Folk.Align.Rec
