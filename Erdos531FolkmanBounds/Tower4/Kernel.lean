module

public import Erdos531FolkmanBounds.Tower4.Straighten

/-! REPORT7 §2. Difference of two uniforms and its transform. -/

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Folk

def segment (N : ℕ) := Ico (0:ℤ) N
def pairs (N : ℕ) := segment N ×ˢ segment N
def diff (p : ℤ × ℤ) := p.1 - p.2

theorem segment_card (N : ℕ) : (segment N).card = N := by simp [segment]
theorem pair_count {N : ℕ} {j : ℤ} (hj : j ∈ box N) :
    (((pairs N).filter (fun p => diff p = j)).card : ℝ) = (N:ℝ) - |(j:ℝ)| := by
  let T := Ico (max 0 (-j)) (min (N:ℤ) (N-j))
  have eq : (pairs N).filter (fun p => diff p = j) = T.image (fun i => (i+j,i)) := by
    ext ⟨x,y⟩
    rw [mem_filter,pairs,mem_product]
    simp only [segment,mem_Ico,diff,T,mem_image,Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨y,by omega,by omega,rfl⟩
    rintro ⟨i,mi,rfl,rfl⟩
    omega
  have inj : Function.Injective (fun i : ℤ => (i+j,i)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [eq,card_image_of_injective _ inj]
  have hx : (T.card : ℤ) = N - |j| := by
    rw [box,mem_Icc] at hj
    unfold T
    rw [Int.card_Ico]
    rcases le_total 0 j with h|h
    · rw [abs_of_nonneg h]; omega
    rw [abs_of_nonpos h]; omega
  exact_mod_cast hx

theorem diff_in {N : ℕ} (p) (hp : p ∈ pairs N) : diff p ∈ box N := by
  simp only [pairs,segment,mem_product,mem_Ico,diff,box,mem_Icc] at *
  omega

theorem av_pairs {V : Type} [AddCommMonoid V] [Module ℝ V] (N : ℕ) (f : ℤ → V) :
    av N f = ((N:ℝ)^2)⁻¹ • ∑ p ∈ pairs N, f (diff p) := by
  rw [av,← sum_fiberwise_of_maps_to (g := diff) (t := box N) diff_in, smul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2),
    sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,pair_count hj,D_inside hj,
    div_eq_inv_mul]

theorem phase_neg (a : Tor) : phase (-a) = conj (phase a) := by
  rw [phase,phase,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
theorem phase_sub (a b : Tor) : phase (a-b) = phase a * conj (phase b) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

def geom (N : ℕ) (a : Tor) := ∑ i ∈ segment N, phase (i • a)
def K (N : ℕ) (a : Tor) := ‖geom N a‖^2 / (N:ℝ)^2

theorem transform (N : ℕ) (a : Tor) :
    av N (fun j => phase (j • a)) = (K N a : ℂ) := by
  rw [av_pairs,pairs,sum_product]
  simp only [diff,sub_smul,phase_sub,← mul_sum,← sum_mul,← map_sum]
  change ((N:ℝ)^2)⁻¹ • (geom N a * conj (geom N a)) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.real_smul,
    ← Complex.ofReal_mul, K, div_eq_inv_mul]

theorem geom_le (N : ℕ) (a : Tor) : ‖geom N a‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simp [segment_card]
theorem K_nn (N : ℕ) (a : Tor) : 0 ≤ K N a := by unfold K; positivity
theorem K_le (N : ℕ) (a : Tor) : K N a ≤ 1 := by
  exact div_le_one_of_le₀ (by gcongr; exact geom_le N a) (sq_nonneg _)
theorem K_zero {N : ℕ} (h : 0 < N) : K N 0 = 1 := by
  simp [K,geom,segment_card,h.ne']
theorem K_neg (N : ℕ) (a : Tor) : K N (-a) = K N a := by
  simp only [K,geom,smul_neg,phase_neg,← map_sum,RCLike.norm_conj]

theorem geom_diff (N : ℕ) (a : Tor) :
    geom N a * (phase a - 1) = phase ((N:ℤ) • a) - 1 := by
  induction N with
  | zero => simp [geom,segment]
  | succ N ih =>
    have eq : segment (N+1) = insert (N:ℤ) (segment N) := by
      ext
      simp only [segment,mem_insert,mem_Ico]
      omega
    have m : (N:ℤ) ∉ segment N := by simp [segment]
    have g : geom (N+1) a = phase ((N:ℤ) • a) + geom N a := by
      rw [geom,eq,sum_insert m]; rfl
    rw [g,add_mul,ih,Nat.cast_succ,add_smul,one_smul,phase_add]
    ring
#print axioms transform
end Folk
