module

public import Erdos531FolkmanBounds.Tower4.FullBox

/-! REPORT7 §6 lines 300–307. The restricted function lives on [1,Z],
so endpoint positions are shifted by one. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def windowFn (f : ℕ → ℝ) (q y Z : ℕ) (j : ℕ) :=
  if j ∈ Icc 1 Z then f (y+q*(j-1)) else 0

def winBox (f : ℕ → ℝ) (q y M n : ℕ) :=
  boxMean M n (fun j => f (y+q*j))

variable {q M n Z y P H : ℕ}

theorem window_bound {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) (q y Z j : ℕ) :
    |windowFn f q y Z j| ≤ 1 := by
  unfold windowFn
  split
  · exact hf _
  simp

theorem window_support (f : ℕ → ℝ) (q y Z j : ℕ) (m : j ∉ Icc 1 Z) :
    windowFn f q y Z j = 0 := ite_eq_right m

theorem restrict_window (f : ℕ → ℝ) (q y : ℕ) (hm : 0 < M)
    (hn : 2 ≤ n) (fit : 1+n*(M-1) ≤ Z) (le : Z < P) :
    winBox f q y M n ≤ ((P:ℝ)/M)^(2*n) * U n P (windowFn f q y Z) := by
  have hP : NeZero P := ⟨by omega⟩
  have hp : M ≤ P := by
    have := Nat.mul_le_mul_right (M-1) (show 1 ≤ n by omega)
    omega
  let g := liftC P (windowFn f q y Z)
  have eq : winBox f q y M n = boxMean M n (progressionSeq g 1 1) := by
    apply boxMean_congr
    intro j hj
    have t : 1+j ∈ Icc 1 Z := mem_Icc.mpr ⟨by omega,by omega⟩
    unfold g
    rw [progressionSeq,Nat.cast_one,one_mul,
      show (1:ZMod P)+j = ↑(1+j:ℕ) by simp,liftC,
      ZMod.val_natCast_of_lt (by omega),windowFn,ite_eq_left t,show 1+j-1=j by omega]
  rw [eq,U_eq,← box_full _ (by omega) 1]
  exact boxMean_mono hm hp hn _

theorem winBox_one (f : ℕ → ℝ) (q y M : ℕ) :
    winBox f q y M 1 = (avg (range M) (fun j => f (y+q*j)))^2 :=
  boxMean_one _ _

def cycBox (f : ℕ → ℝ) (P q y M n : ℕ) :=
  boxMean M n (progressionSeq (liftC P f) q (y:ZMod P))

theorem cycBox_eq (f : ℕ → ℝ) (fit : y+q*(n*(M-1)) < P) :
    cycBox f P q y M n = winBox f q y M n := by
  have hP : NeZero P := ⟨by omega⟩
  apply boxMean_congr
  intro j hj
  have t := Nat.mul_le_mul_left q hj
  rw [progressionSeq,liftC,← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]

theorem cycBox_le {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) (P q y M n : ℕ) :
    cycBox f P q y M n ≤ 1 := boxMean_le _ _ _ (fun _ => hf _)

theorem cycBox_sum [NeZero P] (f : ℕ → ℝ) (q M n : ℕ) :
    shortCube (liftC P f) n q M = avg (range P) (fun y => cycBox f P q y M n) := by
  rw [short_boxes,cyc_range]
  rfl

theorem winBox_outside {f : ℕ → ℝ} (supp : ∀ i, i ∉ Icc 1 H → f i = 0)
    (hy : H < y) : winBox f q y M n = 0 := by
  rw [← boxMean_zero_fn M n]
  exact boxMean_congr M n _ _ fun j _ => supp _ (by rw [mem_Icc]; omega)

#print axioms restrict_window
#print axioms cycBox_eq
end Folk
