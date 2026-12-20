module

public import Erdos531FolkmanBounds.Tower4.Uniform

/-! REPORT7 §6 line 277. Cyclic formulations of cube and U. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {P n : ℕ} [NeZero P]

def liftC (P : ℕ) (f : ℕ → ℝ) (z : ZMod P) := f z.val

theorem cube_eq (P : ℕ) [NeZero P] (f : ℕ → ℝ) (h : Fin n → ℕ) :
    cube n P f h = faceMean (liftC P f) (fun i => h i) := by
  rw [faceMean,cyc_range,avg,card_range,cube]
  congr 1
  apply sum_congr rfl
  intro z _
  unfold vertices
  apply prod_congr rfl
  intro t _
  rw [cyclic,liftC,← Nat.cast_sum,← Nat.cast_add,ZMod.val_natCast]

theorem cart_cast (f : Dirs n P → ℝ) :
    avg (cart (range P) n) (fun h => f (fun i => h i)) =
    avg (cart univ n) f := by
  induction n with
  | zero =>
    rw [avg_zero,avg_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [avg_join,avg_join]
    have eq (t : ℕ) (h : Fin n → ℕ) :
        (fun i => (↑(Fin.cons (α := fun _ => ℕ) t h i) : ZMod P)) =
          Fin.cons (α := fun _ => ZMod P) (t:ZMod P) (fun i => (h i:ZMod P)) := by
      funext i
      cases i using Fin.cases <;> simp
    have e (t : ℕ) := ih (fun h => f (Fin.cons (t : ZMod P) h))
    simp only [eq,e]
    rw [← cyc_eq,cyc_range]

def uniformU (n : ℕ) (f : ZMod P → ℝ) := avg (cart univ n) (faceMean f)

theorem U_eq (P : ℕ) [NeZero P] (n : ℕ) (f : ℕ → ℝ) : U n P f = uniformU n (liftC P f) := by
  rw [uniformU,← cart_cast,avg,cart_card,card_range,Nat.cast_pow]
  simp only [U,cube_eq,cart]

theorem cyc_square (f : ZMod P → ℝ) :
    avg univ (fun t => cycMean (fun z => f z * f (z+t))) = (cycMean f)^2 := by
  simp only [cyc_eq]
  rw [avg_swap]
  have a (z : ZMod P) : avg univ (fun t => f z * f (z+t)) = f z * avg univ f := by
    rw [avg_mul,← cyc_eq,cyc_shift,cyc_eq]
  simp only [a]
  rw [sq]
  have e : ∀ z, f z * avg univ f = avg univ f * f z := fun _ => mul_comm _ _
  simp only [e,avg_mul]

theorem uniformU_succ (f : ZMod P → ℝ) (n : ℕ) :
    uniformU (n+1) f = avg (cart univ n) (fun h => faceMean f h ^ 2) := by
  unfold uniformU
  rw [avg_join,avg_swap]
  apply congrArg (avg _)
  funext h
  rw [faceMean,← cyc_square]
  apply congrArg (avg _)
  funext t
  unfold faceMean
  apply congrArg cycMean
  funext z
  simp only [vertices_succ,Fin.cons_succ,Fin.cons_zero]

omit [NeZero P] in
theorem vertices_zero (f : ZMod P → ℝ) (h : Dirs 0 P) : vertices f h = f := by
  funext z
  have e : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s
    rw [mem_singleton]
    exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
  rw [vertices,e,prod_singleton,sum_empty,add_zero]

theorem uniformU_one (f : ZMod P → ℝ) : uniformU 1 f = (cycMean f)^2 := by
  rw [uniformU_succ,avg_zero,faceMean,vertices_zero]
#print axioms U_eq
#print axioms uniformU_succ
end Folk
