module

public import Erdos531FolkmanBounds.Tower4.CubeMean

/-! REPORT7 §6 line 292. Triangular sampling at length P is uniform
modulo P, also for independent directions. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
variable {P n : ℕ} [NeZero P]

theorem segment_range (N : ℕ) : segment N = (range N).image (fun i : ℕ => (i:ℤ)) := by
  ext i
  simp only [segment,mem_Ico,mem_image,mem_range]
  constructor
  · intro h
    exact ⟨i.toNat,by omega,by omega⟩
  rintro ⟨j,h,rfl⟩
  omega

theorem triangle_endpoints (M : ℕ) (f : ℤ → ℝ) :
    av M f = avg (range M) (fun i => avg (range M) (fun j => f ((i:ℤ)-j))) := by
  rw [av_pairs,pairs,sum_product,segment_range]
  have inj : Function.Injective (fun i : ℕ => (i:ℤ)) := by intro i j h; exact Int.ofNat_injective h
  simp only [sum_image inj.injOn,avg,card_range,← sum_div,smul_eq_mul,diff]
  rw [← div_eq_inv_mul,sq,div_mul_eq_div_div]

theorem av_mod (f : ZMod P → ℝ) :
    av P (fun j => f (j:ZMod P)) = avg univ f := by
  rw [triangle_endpoints,avg_swap]
  have e (j : ℕ) : avg (range P) (fun i => f (((i:ℤ)-j:ℤ) : ZMod P)) = avg univ f := by
    simp only [Int.cast_sub,Int.cast_natCast]
    simp only [sub_eq_add_neg]
    have b := cyc_shift f (-(j:ZMod P))
    rw [cyc_range,cyc_eq] at b
    simpa only [add_comm] using b
  simp only [e,avg_const (nonempty_range_iff.mpr (NeZero.ne P))]

theorem vec_mod (f : Dirs n P → ℝ) :
    vecAv P (fun h : Tup n => f (fun i => h i)) = avg (cart univ n) f := by
  induction n with
  | zero =>
    rw [vec_zero,avg_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [vec_join,avg_join]
    have e (t : ℤ) (h : Tup n) :
        (fun i => (join t h i : ZMod P)) =
        Fin.cons (α := fun _ => ZMod P) (t:ZMod P) (fun i => (h i:ZMod P)) := by
      funext i
      cases i using Fin.cases <;> simp
    have a (t : ℤ) := ih (fun y => f (Fin.cons (t:ZMod P) y))
    simp only [e,a]
    exact av_mod (fun t => avg (cart univ n) (fun y => f (Fin.cons t y)))

theorem second_identity (f : ZMod P → ℝ) (n : ℕ) :
    vecAv P (fun h : Tup n => ‖cubeLine f h‖^2) = uniformU (n+1) f := by
  rw [uniformU_succ]
  simp only [cubeLine,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact vec_mod (fun h : Dirs n P => faceMean f h ^ 2)
#print axioms second_identity
end Folk
