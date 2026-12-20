module

public import Erdos531FolkmanBounds.Tower3.AlignRetained

/-! Finite Fourier inversion on an interval with no wraparound. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

open scoped ComplexConjugate
variable {H N : ℕ}

def transform (P : Law Vertex) (θ : Tor) : ℂ :=
  ∑ v ∈ P.supp, P.wt v • phase (v.1 • (-θ))

def differences (P : Law Vertex) : Law Vertex :=
  (P.bindPairs fun _ => P).push fun v => v.1 - v.2

theorem differences_ev (P : Law Vertex) (f : Vertex → ℝ) :
    (differences P).ev f = P.ev fun v => P.ev fun w => f (v-w) := by
  rw [differences,Law.push_ev]
  simp only [Law.ev,Law.bindPairs,sum_sigma,mul_sum,mul_assoc]

theorem differences_mem {P : Law Vertex} {v : Vertex} (h : v ∈ (differences P).supp) :
    ∃ x ∈ P.supp, ∃ y ∈ P.supp, v = x-y := by
  obtain ⟨⟨x,y⟩,mem,e⟩ := mem_image.mp h
  exact ⟨x,(mem_sigma.mp mem).1,y,(mem_sigma.mp mem).2,e.symm⟩

theorem push_complex {α β : Type} [DecidableEq β] (M : Law α) (φ : α → β) (f : β → ℂ) :
    (∑ u ∈ (M.push φ).supp, (M.push φ).wt u • f u) =
      ∑ v ∈ M.supp, M.wt v • f (φ v) := by
  rw [← sum_fiberwise_of_maps_to (s := M.supp) (t := M.supp.image φ) (g := φ)
    (fun v hv => mem_image_of_mem _ hv) (fun v => M.wt v • f (φ v))]
  apply sum_congr rfl
  intro i _
  change (∑ v ∈ M.supp with φ v = i, M.wt v) • _ = _
  rw [sum_smul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

theorem differences_ft (P : Law Vertex) (θ : Tor) :
    transform (differences P) θ = ↑(‖transform P θ‖^2) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold transform
  rw [differences,push_complex _ _ (fun z : Vertex => phase (z.1 • (-θ))),map_sum,sum_mul]
  simp only [Law.bindPairs,sum_sigma,Prod.fst_sub,sub_smul,phase_sub,
    mul_sum,Complex.real_smul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem orthogonal [NeZero N] (z : ℤ) (small : |z| < (N:ℤ)) :
    (∑ a : ZMod N, (phase (z • ZMod.toAddCircle a)).re) = if z = 0 then (N:ℝ) else 0 := by
  let f (x : ZMod N) : ℝ := if x = 0 then 1 else 0
  have ft1 (a : ZMod N) : ft f a = 1 := by
    rw [ft,ZMod.dft_apply]
    simp [f,apply_ite Complex.ofReal,mul_ite]
  have b := congrArg Complex.re (fourier_back f (z : ZMod N))
  have zero : (z : ZMod N) = 0 ↔ z = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun d => ?_,fun e => by rw [e]; exact dvd_zero _⟩
    by_contra h
    exact small.not_ge (Int.le_of_dvd (abs_pos.mpr h) (by rcases abs_choice z with e|e <;> rw [e] <;> simp [d]))
  have eq (a : ZMod N) : ZMod.toAddCircle (a*(z:ZMod N)) = z • ZMod.toAddCircle a := by
    rw [← map_zsmul,zsmul_eq_mul,mul_comm]
  simp only [ft1,eq,Complex.re_sum,mul_one] at b
  rw [← b]
  by_cases hz : z = 0 <;> simp [f,zero,hz]

theorem inverse [NeZero N] (P : Law Vertex) (h : ℤ)
    (small : ∀ v ∈ P.supp, |h-v.1| < (N:ℤ)) :
    (∑ a : ZMod N, (phase (h • ZMod.toAddCircle a) * transform P (ZMod.toAddCircle a)).re) =
      N * P.mass (fun v => v.1 = h) := by
  simp only [transform,mul_sum,mul_smul_comm,← phase_add,smul_neg,← sub_eq_add_neg,
    ← sub_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul,Law.mass]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [← mul_sum,orthogonal _ (small v hv)]
  by_cases e : v.1 = h
  · simp [e,mul_comm]
  simp [e,sub_eq_zero,Ne.symm e]

theorem power [NeZero N] (P : Law Vertex) (h : ℤ)
    (small : ∀ v ∈ P.supp, ∀ w ∈ P.supp, |h-(v.1-w.1)| < (N:ℤ)) :
    (∑ a : ZMod N, (phase (h • ZMod.toAddCircle a)).re * ‖transform P (ZMod.toAddCircle a)‖^2) =
      N * (differences P).mass (fun v => v.1 = h) := by
  have b (v) (hv : v ∈ (differences P).supp) : |h-v.1| < (N:ℤ) := by
    obtain ⟨u,hu,w,hw,rfl⟩ := differences_mem hv
    exact small u hu w hw
  rw [← inverse _ _ b]
  simp only [differences_ft,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

#print axioms differences_ev
#print axioms differences_mem
#print axioms push_complex
#print axioms differences_ft
#print axioms orthogonal
#print axioms inverse
#print axioms power
end Folk.Align
