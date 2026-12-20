module

public import Erdos531FolkmanBounds.Tower4.Deviation

/-! REPORT7 §3.2 line 129. Use arcs of radius 1/(16N) so that
the elementary Lipschitz bound suffices on the inner arc. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem Law.union_bound {α ι : Type} (P : Law α) (p : α → Prop) (I : Finset ι)
    (q : ι → α → Prop) (cover : ∀ z, p z → ∃ i ∈ I, q i z) :
    P.mass p ≤ ∑ i ∈ I, P.mass (q i) := by
  unfold Law.mass
  rw [sum_comm]
  apply sum_le_sum
  intro z hz
  have nn (i) (_ : i ∈ I) : 0 ≤ if q i z then P.wt z else 0 :=
    by split; exact P.nn _ hz; exact le_rfl
  split
  · next h =>
      obtain ⟨i,hi,m⟩ := cover z h
      have t := single_le_sum nn hi
      rwa [ite_eq_left m] at t
  exact sum_nonneg nn

theorem small_arc {μ : Law Tor} {N : ℕ} (hn : 0 < N) (a : Tor) :
    μ.mass (fun z => ‖z-a‖ ≤ 1/(16*N)) ≤ 2*smooth μ N a := by
  rw [smooth,mul_sum]
  apply sum_le_sum
  intro z hz
  split
  · next h =>
      have u := mul_le_mul_of_nonneg_left (K_close hn h) (μ.nn z hz)
      linarith
  exact mul_nonneg (by norm_num) (mul_nonneg (μ.nn _ hz) (K_nn _ _))

theorem flat_arc {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f)
    {N : ℕ} (hn : 0 < N) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (flat : variance N f ≤ r^(10^6:ℕ)) {m d : ℕ} (md : d < m*2) (ds : d < 500000)
    {a : Tor} (far : r⁻¹^m ≤ 2*N*‖a‖) :
    μ.mass (fun z => ‖z-a‖ ≤ 1/(16*N)) ≤ r^d := by
  have t : variance N f ≤ (r^500000)^2 := by rw [← pow_mul]; exact flat
  have h := hf.smooth_le hn (by positivity) t a
  have k := K_tail hn (by positivity) far
  rw [← pow_mul,inv_pow,inv_inv] at k
  apply (small_arc hn a).trans
  linarith [pow_gap hr sm md,pow_gap hr sm ds,pow_pos hr d]

def mesh (N : ℕ) (a : Tor) (j : ℤ) := a + ((j : ℝ) / (16*N) : ℝ)

theorem mesh_cover {N : ℕ} (hn : 0 < N) (a z : Tor) (h : ‖z-a‖ ≤ 6/N) :
    ∃ j ∈ box 100, ‖z-mesh N a j‖ ≤ 1/(16*N) := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have n' : (1:ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨x,hx,nx⟩ := shortLift (z-a)
  let j := round (x*(16*N))
  have hj : |x*(16*N) - (j:ℝ)| ≤ 1/2 := abs_sub_round _
  have lim : |x*(16*N)| ≤ 96 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 16*(N:ℝ)),nx]
    rw [le_div_iff₀ n] at h
    linarith
  have mj : |(j:ℝ)| ≤ 100 := by
    have p := abs_le.mp hj
    have q := abs_le.mp lim
    exact abs_le.mpr (by constructor <;> linarith)
  refine ⟨j,?_,?_⟩
  · rw [box,mem_Icc]
    exact_mod_cast abs_le.mp mj
  have u : |x - (j:ℝ)/(16*N)| ≤ 1/(16*N) := by
    rw [sub_div' (by positivity : (16:ℝ)*N ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < 16*(N:ℝ)),div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have half : 1/(16*(N:ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [mesh,← sub_sub,← hx,← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; exact u.trans half)]
  exact u

theorem covered_arcs {μ : Law Tor} {f : ℤ → ℂ} (hf : spectrum μ f)
    {N : ℕ} (hn : 0 < N) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (flat : variance N f ≤ r^(10^6:ℕ)) (A : Finset Tor) :
    μ.mass (fun z => r⁻¹^8100/N < ‖z‖ ∧ ∃ a ∈ A, ‖z-a‖ ≤ 6/N) ≤
      A.card * (201*r^15000) := by
  let p (a z : Tor) := r⁻¹^8100/N < ‖z‖ ∧ ‖z-a‖ ≤ 6/N
  have n : (0:ℝ) < N := by exact_mod_cast hn
  apply le_trans (μ.union_bound _ A p (by
    rintro z ⟨h,a,m,t⟩
    exact ⟨a,m,h,t⟩))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a _
  let q (j : ℤ) (z : Tor) := p a z ∧ ‖z-mesh N a j‖ ≤ 1/(16*N)
  apply le_trans (μ.union_bound _ (box 100) q (by
    intro z hz
    obtain ⟨j,m,t⟩ := mesh_cover hn a z hz.2
    exact ⟨j,m,hz,t⟩))
  have eq : (201:ℝ) * r^15000 = ∑ _j ∈ box 100, r^15000 := by
    rw [sum_const,nsmul_eq_mul,box_card]
    norm_num
  rw [eq]
  apply sum_le_sum
  intro j _
  by_cases ex : ∃ z, q j z
  · obtain ⟨z,⟨far,_⟩,close⟩ := ex
    have h : r⁻¹^8000 ≤ 2*N*‖mesh N a j‖ := by
      have t := norm_add_le (z-mesh N a j) (mesh N a j)
      rw [sub_add_cancel] at t
      rw [div_lt_iff₀ n] at far
      rw [le_div_iff₀ (by positivity)] at close
      have u := inv_gap hr sm (show 0 < 8000 by decide)
      rw [pow_zero] at u
      linarith [mul_le_mul_of_nonneg_left t n.le,inv_gap hr sm (show 8000 < 8100 by decide)]
    exact (μ.mass_mono (q := fun z => ‖z-mesh N a j‖ ≤ 1/(16*N)) (fun _ hz => hz.2)).trans
      (flat_arc hf hn hr sm flat (by decide : 15000 < 8000*2) (by decide) h)
  push Not at ex
  simp [Law.mass,ex,pow_nonneg hr.le]
#print axioms covered_arcs
end Folk
