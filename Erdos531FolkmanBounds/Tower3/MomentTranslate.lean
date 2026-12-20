module

public import Erdos531FolkmanBounds.Tower3.MomentEnergy

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {m T : ℕ}

def scale (q : ℕ) (x : Tup m) := stretch (fun _ => 1) q x

theorem scale_join (q : ℕ) (x : Tup m) (t : ℤ) :
    scale q (join t x) = join ((q:ℤ)*t) (scale q x) := by
  simp only [scale,stretch_join,pow_one]

theorem affine_join (q : ℕ) (w : Tup (m+1)) (x : Tup m) (t : ℤ) :
    affine w q (join t x) =
      join (w 0 + (q:ℤ)*t) (affine (fun i => w i.succ) q x) := by
  funext i
  cases i using Fin.cases <;> simp [affine]

theorem centre_line {f : ℤ → ℂ} (hf : admissible f) (T q : ℕ) (w : ℤ) :
    (av T fun i => f (w+(q:ℤ)*i)).re ≤ (av T fun i => f ((q:ℤ)*i)).re := by
  obtain ⟨μ,h⟩ := hf.2
  have e : av T (fun i => f (w+(q:ℤ)*i)) =
      ∑ a ∈ μ.supp, μ.wt a • ((K T (q • a):ℂ)*phase (w • a)) := by
    simp only [av,h _,smul_sum,add_smul,phase_add]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [← Folk.transform,← av_mul,av,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (q:ℤ),mul_smul,natCast_zsmul,mul_comm (phase _),smul_comm]
  rw [e,(h.dilate q).average,Complex.ofReal_re,Law.push_ev,Complex.re_sum]
  apply sum_le_sum
  intro a ha
  rw [Complex.smul_re,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (μ.nn a ha)
  exact mul_le_of_le_one_right (K_nn _ _) ((Complex.re_le_norm _).trans_eq (phase_norm _))

theorem centre_vec {f : Tup m → ℝ} (hf : SlotReal f) (T q : ℕ) (w : Tup m) :
    vecAv T (fun x => f (affine w q x)) ≤ vecAv T (fun x => f (scale q x)) := by
  induction m with
  | zero => rw [vec_zero,vec_zero,Subsingleton.elim (affine w q _) (scale q _)]
  | succ m ih =>
    rw [vec_join,vec_join]
    simp only [affine_join,scale_join]
    let u : Tup m := fun i => w i.succ
    have a (t : ℤ) : SlotReal (fun y : Tup m => f (join t y)) := by
      intro x i
      simpa only [join_update_succ] using hf (join t x) i.succ
    apply (av_mono (N := T) (fun t _ => ih (a (w 0+(q:ℤ)*t)) u)).trans
    rw [vec_swap,vec_swap]
    apply vec_mono
    intro x
    obtain ⟨g,hg,eq⟩ := hf (join 0 (scale q x)) 0
    simp only [join_update_zero] at eq
    simp only [eq,av_re]
    exact centre_line hg T q _

theorem real_sq {z : ℂ} (h : UnitReal z) : (z*z).re = z.re^2 := by
  rw [← h.2.2,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re,sq]

theorem square_slots {f : Tup m → ℂ} (h : SlotPD f) (u : ∀ y, UnitReal (f y)) :
    SlotReal (fun x => (f x).re^2) := by
  intro x i
  exact ⟨_,(h x i).mul (h x i),fun t => (real_sq (u _)).symm⟩

#print axioms scale_join
#print axioms affine_join
#print axioms centre_line
#print axioms centre_vec
#print axioms real_sq
#print axioms square_slots
end Folk.Moment
