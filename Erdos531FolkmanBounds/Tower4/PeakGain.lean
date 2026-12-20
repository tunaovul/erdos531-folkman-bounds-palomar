module

public import Erdos531FolkmanBounds.Tower4.CountStage
public import Erdos531FolkmanBounds.Tower4.RestartSize

/-! REPORT7 §7 lines 340, 361–365. Each refinement raises the sum
of the two maximal densities by at least half an increment. -/

@[expose] public section

noncomputable section
namespace Folk

variable {k m n d L : ℕ} {χ : ℕ → Bool} {A : Bool → Prog}

def peakSum (n : ℕ) (χ : ℕ → Bool) (A : Bool → Prog) :=
  (A false).avgOn (colourInd n χ false) + (A true).avgOn (colourInd n χ true)

theorem peakSum_bounds (n : ℕ) (χ : ℕ → Bool) (A : Bool → Prog) :
    0 ≤ peakSum n χ A ∧ peakSum n χ A ≤ 2 := by
  have f := (A false).bounds n χ false
  have t := (A true).bounds n χ true
  unfold peakSum
  constructor <;> linarith

theorem peakSum_gain (hk : 2 ≤ k) (a : Peaks n χ d L A) (h : Raise k m n d L χ A) :
    ∃ d' L' B, Peaks n χ d' L' B ∧ L ≤ L' ^ baseR k m ∧
      peakSum n χ A + increment k / 2 ≤ peakSum n χ B := by
  obtain ⟨c,Q,div,cost,len,gain⟩ := h
  have q : Q.vol ≤ d*L := Nat.cast_le.mp
    (cost.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (eps_unit hk)))
  obtain ⟨B,b⟩ := peaks_exist χ Q.hd Q.hl (q.trans a.fit)
  refine ⟨_,_,B,b,len,?_⟩
  have up := gain.trans_le ((b.peak c).best Q (b.step c).symm (b.len c).symm)
  have down := peak_loss (P := A (!c)) (b.peak (!c)) (ε := epsilon k)
    (by rw [a.step,b.step]; exact div) (by rw [b.vol,a.vol]; exact cost)
  unfold peakSum
  cases c <;> simp only [Bool.not_true,Bool.not_false] at down <;>
    linarith only [up,down,eps_drop hk]

theorem peakSum_limit (hk : 2 ≤ k) : 2 < (restarts k : ℝ) * (increment k / 2) := by
  have p : 0 < (invU k k : ℝ) := by exact_mod_cast invU_pos hk k
  unfold restarts increment u
  push_cast
  rw [inv_pow]
  field_simp
  linarith

#print axioms peakSum_gain
#print axioms peakSum_limit
end Folk
