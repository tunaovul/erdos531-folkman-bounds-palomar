module

public import Erdos531FolkmanBounds.Tower4.Waves

/-! REPORT7 §3.2, lines 140–142. Column expansion with paired frequencies. -/

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Folk

def Plane.ν (W : Plane) (t : ℤ) := (W.cols t).2.choose
theorem Plane.column (W : Plane) (t x : ℤ) :
    W.W x t = ∑ a ∈ (W.ν t).supp, (W.ν t).wt a • phase (x • a) :=
  (W.cols t).2.choose_spec x

abbrev Column := (_t : ℤ) × (Tor × Tor)
def columnLaw (W : Plane) {N : ℕ} (hn : 0 < N) : Law Column where
  supp := (box N).sigma fun t => (W.ν t).supp ×ˢ (W.ν t).supp
  wt p := D N p.1 * ((W.ν p.1).wt p.2.1 * (W.ν p.1).wt p.2.2)
  nn p hp := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_sigma.mp hp).2
    exact mul_nonneg (D_nn _ _) (mul_nonneg ((W.ν _).nn _ a) ((W.ν _).nn _ b))
  total := by
    rw [sum_sigma]
    apply le_trans _ (D_total hn).le
    apply sum_le_sum
    intro t _
    dsimp only
    rw [← mul_sum]
    apply mul_le_of_le_one_right (D_nn _ _)
    rw [sum_product]
    simp only [← mul_sum,← sum_mul]
    have h := (W.ν t).total
    exact (mul_le_of_le_one_left (sum_nonneg (W.ν t).nn) h).trans h

def colFreq (p : Column) := p.2.1 - p.2.2
def colAmp (v : Vertex) (p : Column) := phase (p.1 • v.2 - v.1 • p.2.1)

theorem colAmp_norm (v : Vertex) (p : Column) : ‖colAmp v p‖ ≤ 1 := (phase_norm _).le

theorem col_expand (W : Plane) (v : Vertex) (x t : ℤ) :
    W.W (x-v.1) t * conj (W.W x t) * phase (t • v.2) =
      ∑ p ∈ (W.ν t).supp ×ˢ (W.ν t).supp,
        ((W.ν t).wt p.1 * (W.ν t).wt p.2) •
          (colAmp v ⟨t,p⟩ * phase (x • colFreq ⟨t,p⟩)) := by
  rw [W.column,W.column,map_sum,sum_product,sum_mul,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  have eq : phase ((x-v.1) • a) * conj (phase (x • b)) * phase (t • v.2) =
      phase (t • v.2 - v.1 • a) * phase (x • (a-b)) := by
    rw [← phase_sub,← phase_add,← phase_add,sub_smul,smul_sub]
    congr 1
    abel
  simp only [Complex.real_smul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal,colAmp,colFreq]
  rw [← eq]
  ring

theorem column_wave (W : Plane) {N : ℕ} (hn : 0 < N) (v : Vertex) (x : ℤ) :
    wave (columnLaw W hn) colFreq (colAmp v) x =
      av N (fun t => W.W (x-v.1) t * conj (W.W x t) * phase (t • v.2)) := by
  unfold wave columnLaw av
  dsimp only
  rw [sum_sigma]
  apply sum_congr rfl
  intro t _
  rw [col_expand,smul_sum]
  exact sum_congr rfl fun _ _ => mul_smul _ _ _

theorem R_wave (W : Plane) {N : ℕ} (hn : 0 < N) :
    wave (columnLaw W hn) colFreq (fun _ => 1) = fun x => (W.R N x : ℂ) := by
  have zero : (fun _ : Column => (1:ℂ)) = colAmp 0 := by
    funext p
    simp [colAmp]
  rw [zero]
  funext x
  rw [column_wave]
  simp [Plane.R,av,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

def density (W : Plane) (N : ℕ) (v : Vertex) (x : ℤ) :=
  ∑ a ∈ (W.μ x).supp, (W.μ x).wt a * W.B N ((x,a)-v)

theorem density_wave (W : Plane) {N : ℕ} (hn : 0 < N) (v : Vertex) (x : ℤ) :
    density W N v x = (wave (columnLaw W hn) colFreq (colAmp v) x).re := by
  rw [column_wave]
  unfold density Plane.B av
  simp only [Prod.fst_sub,Prod.snd_sub,Complex.re_sum,Complex.smul_re,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [W.rows x t,map_sum,mul_sum,sum_mul,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  have e : phase (-(t • (a-v.2))) = conj (phase (t • a)) * phase (t • v.2) := by
    rw [← phase_neg,← phase_add,smul_sub]
    congr 1
    abel
  rw [e,Complex.real_smul,map_mul,Complex.conj_ofReal]
  rw [show W.W (x-v.1) t * (↑((W.μ x).wt a) * conj (phase (t • a))) * phase (t • v.2) =
    (W.μ x).wt a • (W.W (x-v.1) t * (conj (phase (t • a)) * phase (t • v.2))) by
      rw [Complex.real_smul]; ring, Complex.smul_re,smul_eq_mul]
  ring
#print axioms density_wave
end Folk
