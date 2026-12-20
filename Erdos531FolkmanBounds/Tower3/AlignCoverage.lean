module

public import Erdos531FolkmanBounds.Tower3.AlignSlope

/-! From (7) to pointwise coverage of all heavy balls. Use the mesh from
work.Arcs and K_linear on pairs of points within one mesh arc. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H W X₀ : ℕ} {μ : Law Tor}

def residual (μ : Law Tor) (H : ℕ) (p : Tor → Prop) :=
  μ.ev fun z => if p z then smooth μ H z else 0

theorem smooth_nn (μ : Law Tor) (H : ℕ) (z : Tor) : 0 ≤ smooth μ H z :=
  sum_nonneg fun b hb => mul_nonneg (μ.nn b hb) (K_nn _ _)

theorem residual_nn (μ : Law Tor) (H : ℕ) (p : Tor → Prop) : 0 ≤ residual μ H p :=
  μ.ev_nn fun z _ => by split; exact smooth_nn _ _ _; exact le_rfl

theorem arc_energy (hh : 0 < H) (μ : Law Tor) (p : Tor → Prop) (a : Tor) :
    (μ.mass fun z => p z ∧ ‖z-a‖ ≤ 1/(16*H))^2 ≤ 2*residual μ H p := by
  let s (z : Tor) := p z ∧ ‖z-a‖ ≤ 1/(16*H)
  have h : (0:ℝ) < H := by exact_mod_cast hh
  have inner (z : Tor) (hz : s z) : μ.mass s ≤ 2*smooth μ H z := by
    unfold smooth Law.mass
    rw [mul_sum]
    apply sum_le_sum
    intro b hb
    split
    · next h₁ =>
      have u : ‖b-z‖ ≤ 1/(16*H) + 1/(16*H) := by
        simpa only [sub_sub_sub_cancel_right] using
          (norm_sub_le (b-a) (z-a)).trans (add_le_add h₁.2 hz.2)
      have v := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 4*(H:ℝ))
      have eq : 4*(H:ℝ)*(1/(16*H)+1/(16*H)) = 1/2 := by field_simp; ring
      rw [eq] at v
      have ha : 1 ≤ 2*K H (b-z) := by linarith only [K_linear hh (b-z),v]
      linarith only [mul_le_mul_of_nonneg_left ha (μ.nn b hb)]
    exact mul_nonneg (by norm_num) (mul_nonneg (μ.nn b hb) (K_nn _ _))
  have t (z : Tor) (_ : z ∈ μ.supp) :
      μ.mass s * (if s z then 1 else 0) ≤ 2*(if p z then smooth μ H z else 0) := by
    by_cases hz : s z
    · simpa [hz,hz.1] using inner z hz
    rw [ite_eq_right hz,mul_zero]
    apply mul_nonneg (by norm_num)
    split <;> [exact smooth_nn _ _ _; exact le_rfl]
  have v := μ.ev_mono t
  have ind : (μ.ev fun z => if s z then 1 else 0) = μ.mass s := by
    simp only [Law.ev,Law.mass,mul_ite,mul_one,mul_zero]
    exact sum_congr rfl fun z _ => by by_cases h : s z <;> simp [h]
  rw [Law.ev_mul,ind,Law.ev_mul,← sq] at v
  exact v

theorem ball_energy (hh : 0 < H) (μ : Law Tor) (p : Tor → Prop)
    (a : Tor) {τ : ℝ} (ht : 0 < τ)
    (mass : τ/2 ≤ μ.mass fun z => p z ∧ ‖z-a‖ ≤ 1/(H:ℝ)) :
    τ^2 ≤ 1000000*residual μ H p := by
  let S (j : ℤ) (z : Tor) := p z ∧ ‖z-mesh H a j‖ ≤ 1/(16*H)
  have u := mass.trans (μ.union_bound _ (box 100) S (by
    rintro z ⟨hp,hz⟩
    obtain ⟨j,hj,near⟩ := mesh_cover hh a z
      (hz.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    exact ⟨j,hj,hp,near⟩))
  obtain ⟨j,_,hj⟩ : ∃ j ∈ box 100, τ/500 ≤ μ.mass (S j) := by
    by_contra! b
    have h := u.trans (sum_le_sum fun j hj => (b j hj).le)
    rw [sum_const,nsmul_eq_mul,box_card] at h
    norm_num at h
    linarith
  have v : μ.mass (S j)^2 ≤ 2*residual μ H p := arc_energy hh μ p _
  linarith only [pow_le_pow_left₀ (by positivity) hj 2,v,residual_nn μ H p]

abbrev Family := Finset (Set Vertex)

def outside (A : Family) (i : ℤ) (θ : Tor) := ∀ B ∈ A, (i,θ) ∉ B

def hits (μ : Law Tor) (H : ℕ) (τ δ : ℝ) (A : Family) (i : ℤ) :=
  ∀ ξ, heavy μ H τ ξ → ∃ B ∈ A, δ ≤ μ.mass (fun z => (i,z) ∈ B) ∧
    ∃ θ, ‖θ-ξ‖ ≤ 1/(H:ℝ) ∧ (i,θ) ∈ B

theorem missed (μ : Law Tor) (H : ℕ) (A : Family) (i : ℤ) {τ δ : ℝ}
    (hd : 0 ≤ δ) (small : A.card * δ ≤ τ/2) (fail : ¬ hits μ H τ δ A i) :
    ∃ ξ, τ/2 ≤ μ.mass fun z => outside A i z ∧ ‖z-ξ‖ ≤ 1/(H:ℝ) := by
  unfold hits at fail
  push Not at fail
  obtain ⟨ξ,hξ,none⟩ := fail
  let q (B : Set Vertex) (z : Tor) := (i,z) ∈ B ∧ μ.mass (fun a => (i,a) ∈ B) < δ
  let r (z : Tor) := ∃ B ∈ A, q B z
  have b : μ.mass r ≤ τ/2 := by
    apply (μ.union_bound r A q (fun _ h => h)).trans
    apply le_trans _ small
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro B hB
    by_cases low : μ.mass (fun a => (i,a) ∈ B) < δ
    · exact (μ.mass_mono (fun z hz => hz.1)).trans low.le
    have e : q B = fun _ => False := funext fun z => propext (by simp [q,low])
    rw [e]
    simpa [Law.mass] using hd
  let p (z : Tor) := outside A i z ∧ ‖z-ξ‖ ≤ 1/(H:ℝ)
  have h : τ ≤ μ.mass p + μ.mass r + μ.mass (fun _ => False) := by
    apply hξ.trans
    apply μ.cover3
    intro z hz
    by_cases a : outside A i z
    · exact Or.inl ⟨a,hz⟩
    unfold outside at a
    push Not at a
    obtain ⟨B,hB,hzB⟩ := a
    exact Or.inr (Or.inl ⟨B,hB,hzB,lt_of_not_ge (fun high => none B hB high z hz hzB)⟩)
  have t : μ.mass (fun _ => False) = 0 := by simp [Law.mass]
  refine ⟨ξ,?_⟩
  change τ/2 ≤ μ.mass p
  linarith

theorem charge (hh : 0 < H) (hw : 0 < W) (μ : Law Tor) (A : Family) (i : ℤ)
    {δ : ℝ} (hd : 0 ≤ δ) (small : A.card * δ ≤ tol W/2) :
    flag (¬hits μ H (tol W) δ A i) ≤
      1000000*W^2*residual μ H (outside A i) := by
  unfold flag
  split
  · next fail =>
    obtain ⟨ξ,hξ⟩ := missed μ H A i hd small fail
    have t := ball_energy hh μ (outside A i) ξ (by unfold tol; positivity) hξ
    unfold tol at t
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at t
    linarith only [t]
  exact mul_nonneg (by positivity) (residual_nn _ _ _)

#print axioms smooth_nn
#print axioms residual_nn
#print axioms arc_energy
#print axioms ball_energy
#print axioms missed
#print axioms charge
end Folk.Align
