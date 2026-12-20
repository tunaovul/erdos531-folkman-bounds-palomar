module

public import Erdos531FolkmanBounds.Tower4.Term

/-! REPORT7 §7 line 359. The signed mean over all bases is close
to zero by varying just the top generator. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {m k D h : ℕ}
def stack (R : Fin m → Prog) (P : Prog) : Fin (m+1) → Prog := Fin.snoc R P
@[simp] theorem stack_last (R : Fin m → Prog) (P : Prog) :
    stack R P (Fin.last m) = P := by simp [stack]
@[simp] theorem stack_cast (R : Fin m → Prog) (P : Prog) (i : Fin m) :
    stack R P i.castSucc = R i := by simp [stack]

theorem joint_stack (R : Fin m → Prog) (P : Prog) (g : (Fin (m+1) → ℕ) → ℝ) :
    joint (stack R P) g = joint R (fun y => P.avgOn fun t => g (Fin.snoc y t)) := by
  rw [joint_snoc]
  simp only [stack_cast,stack_last]

structure Layout (k D h : ℕ) (R : Fin m → Prog) (P : Prog) : Prop where
  hk : 2 ≤ k
  dim : m+1 ≤ k
  hh : 2^bigB k ≤ h
  hd : 0 < D
  div : P.step ∣ D
  fit : 2*(D:ℝ)*(k*h:ℝ) ≤ epsilon k*P.vol
  nested : ∀ i, (stack R P i).step ∣ D
  room : ∀ i, (D:ℝ)*h ≤ epsilon k*(stack R P i).vol
  lower : ∀ i x, x < (R i).len →
    P.step ∣ (R i).atIndex x ∧ ((R i).atIndex x:ℝ) ≤ epsilon k*P.vol

def tailSum (I : Subsets (m+1)) (y : Fin m → ℕ) :=
  ∑ i ∈ I.erase (Fin.last m), Fin.snoc (α := fun _ => ℕ) y 0 i

theorem top_sum {I : Subsets (m+1)} (top : Fin.last m ∈ I) (y : Fin m → ℕ) (t : ℕ) :
    (∑ i ∈ I, Fin.snoc (α := fun _ => ℕ) y t i) = t + tailSum I y := by
  rw [← add_sum_erase _ _ top,Fin.snoc_last]
  congr 1
  apply sum_congr rfl
  intro i hi
  cases i using Fin.lastCases with
  | last => exact ((mem_erase.mp hi).1 rfl).elim
  | cast i => simp

namespace Layout
variable {P : Prog} {R : Fin m → Prog} (a : Layout k D h R P)
include a

theorem tail (I : Subsets (m+1)) {y : Fin m → ℕ} (hy : y ∈ domain R) :
    P.step ∣ tailSum I (values R y) ∧
      (tailSum I (values R y):ℝ) ≤ k*epsilon k*P.vol := by
  let s := I.erase (Fin.last m)
  have t (i : Fin (m+1)) (m : i ∈ s) :
      P.step ∣ Fin.snoc (α := fun _ => ℕ) (values R y) 0 i ∧
      (↑(Fin.snoc (α := fun _ => ℕ) (values R y) 0 i):ℝ) ≤ epsilon k*P.vol := by
    cases i using Fin.lastCases with
    | last => exact ((mem_erase.mp m).1 rfl).elim
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact a.lower i _ (mem_range.mp (Fintype.mem_piFinset.mp hy i))
  refine ⟨Finset.dvd_sum (fun i h => (t i h).1),?_⟩
  rw [tailSum,Nat.cast_sum]
  apply (sum_le_sum (s := s) (fun i h => (t i h).2)).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc (k:ℝ)]
  have c : s.card ≤ k := (card_le_univ s).trans (by simpa using a.dim)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c)
    (mul_nonneg (epsilon_pos a.hk).le (Nat.cast_nonneg _))

theorem signed_lower {I : Subsets (m+1)} (top : Fin.last m ∈ I)
    (g : ℕ → ℝ) (b : ∀ j, |g j| ≤ 1) :
    -(4*k*epsilon k) ≤ joint (stack R P) (signed I P g D h) := by
  have u : 0 < h := lt_of_lt_of_le (by positivity) a.hh
  have low := (span_range (show I.Nonempty from ⟨_,top⟩) h).1
  have high := (span_range (show I.Nonempty from ⟨_,top⟩) h).2.trans (Nat.mul_le_mul_right h a.dim)
  have ne : (Icc 1 (spanLen I h)).Nonempty := nonempty_Icc.mpr (u.trans_le low)
  rw [joint_stack]
  apply le_avg (domain_nonempty R)
  intro y hy
  obtain ⟨div,cost⟩ := a.tail I hy
  dsimp only [Prog.avgOn,signed]
  rw [avg_swap]
  apply le_avg ne
  intro j hj
  have jle : j ≤ k*h := (mem_Icc.mp hj).2.trans high
  let z := tailSum I (values R y) + D*j
  have dz : P.step ∣ z := dvd_add div (dvd_mul_of_dvd_left a.div _)
  have zle : (z:ℝ) ≤ (2*k*epsilon k)*P.vol := by
    unfold z
    rw [Nat.cast_add,Nat.cast_mul]
    have t := mul_le_mul_of_nonneg_left (by exact_mod_cast jle : (j:ℝ) ≤ k*h)
      (Nat.cast_nonneg (α := ℝ) D)
    have r := epsilon_pos a.hk
    have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := a.hk; omega)
    have p := mul_nonneg r.le (Nat.cast_nonneg (α := ℝ) P.vol)
    linarith only [cost,t,a.fit,p,mul_le_mul_of_nonneg_right k1 p]
  have e (i) : target I P g D h (Fin.snoc (values R y) (P.atIndex i)) j =
      g (P.atIndex i + z) - P.avgOn g := by
    rw [target,balanced,ite_eq_left hj,top_sum top,add_assoc]
  simp only [e,avg_sub,avg_const P.nonempty]
  have v := (abs_le.mp (P.translate g b dz zle)).1
  change -(4*k*epsilon k) ≤ P.avgOn (fun i => g (i+z)) - P.avgOn g
  linarith

#print axioms signed_lower
end Layout
end Folk
