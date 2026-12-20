module

public import Erdos531FolkmanBounds.Tower3.AlignSampling

/-! Translate one of the two independent endpoints of a difference. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {V m : ℕ}

theorem shift_nat (hv : 0 < V) {f : ℤ → ℝ} (hf : UnitTest f) (a : ℕ) :
    |av V (fun i => f (i + a)) - av V f| ≤ 2*a/V := by
  have hv' := nonempty_range_iff.mpr hv.ne'
  have step (j : ℕ) :
      |avg (range V) (fun i : ℕ => f ((i:ℤ)-j+a)) -
       avg (range V) (fun i : ℕ => f ((i:ℤ)-j))| ≤ 2*a/V := by
    have h := range_translate (fun i : ℕ => f ((i:ℤ)-j)) (fun _ => hf _) V a
    simp only [Nat.cast_add,add_sub_right_comm (↑_ : ℤ) (a : ℤ)] at h
    rw [avg,avg,card_range,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) V)]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [triangle_endpoints,triangle_endpoints,avg_swap,avg_swap (f := fun i j : ℕ => f ((i:ℤ)-j)),
    ← avg_sub]
  apply abs_le.mpr
  exact ⟨le_avg hv' (fun j _ => (abs_le.mp (step j)).1),
    avg_le hv' (fun j _ => (abs_le.mp (step j)).2)⟩

theorem shift_av (hv : 0 < V) {f : ℤ → ℝ} (hf : UnitTest f) (a : ℤ) :
    av V (fun i => f (i + a)) ≤ av V f + 2*|(a : ℝ)|/V := by
  rcases le_total 0 a with h|h
  · have b := (abs_le.mp (shift_nat hv hf a.toNat)).2
    rw [abs_of_nonneg (by exact_mod_cast h : 0 ≤ (a:ℝ))]
    have c : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg h
    simp only [Int.toNat_of_nonneg h,c] at b
    linarith only [b]
  have b := (abs_le.mp (shift_nat hv (f := fun j => f (j+a))
    (fun _ => hf _) (-a).toNat)).1
  have c : ((-a).toNat : ℝ) = -(a:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr h)
  simp only [Int.toNat_of_nonneg (neg_nonneg.mpr h),add_assoc,neg_add_cancel,add_zero,c] at b
  rw [abs_of_nonpos (by exact_mod_cast h : (a:ℝ) ≤ 0)]
  linarith only [b]

theorem shift_box (hv : 0 < V) {f : ℤ → ℝ} (hf : UnitTest f) {a : ℤ}
    {T : ℕ} (ha : a ∈ box T) (q : ℕ) :
    av V (fun i => f (i + (q : ℤ)*a)) ≤ av V f + 2*q*T/V := by
  have b : |(a:ℝ)| ≤ T := by rw [abs_le]; rw [box,mem_Icc] at ha; exact_mod_cast ha
  apply (shift_av hv hf _).trans
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg q),← mul_assoc]
  gcongr

theorem vec_unit (hv : 0 < V) {f : Tup m → ℝ} (hf : UnitTest f) :
    |vecAv V f| ≤ 1 :=
  abs_le.mpr ⟨(vec_const m hv (-1:ℝ)).symm.le.trans
    (vec_mono fun i => (abs_le.mp (hf i)).1),
    (vec_mono fun i => (abs_le.mp (hf i)).2).trans_eq (vec_const m hv _)⟩

theorem shift_vec (hv : 0 < V) {f : Tup m → ℝ} (hf : UnitTest f) {a : Tup m}
    {T : ℕ} (ha : ∀ j, a j ∈ box T) :
    vecAv V (fun i => f (i + a)) ≤ vecAv V f + 2*m*T/V := by
  induction m with
  | zero =>
    rw [vec_zero,vec_zero,Subsingleton.elim ((fun _ : Fin 0 => (0:ℤ)) + a) (fun _ => 0)]
    simp
  | succ m ih =>
    let t : Tup m := fun j => a j.succ
    have eq (i : ℤ) (v : Tup m) : join i v + a = join (i+a 0) (v+t) := by
      funext j
      cases j using Fin.cases <;> simp [t]
    rw [vec_join,vec_join]
    simp only [eq]
    let g (i : ℤ) := vecAv V fun v : Tup m => f (join i v)
    have b : UnitTest g := fun _ => vec_unit hv fun _ => hf _
    have h := shift_box hv b (ha 0) 1
    simp only [Nat.cast_one,one_mul,mul_one] at h
    have u := av_loss hv fun i => ih (f := fun v => f (join (i+a 0) v)) (fun _ => hf _)
      (a := t) (fun j => ha j.succ)
    apply u.trans
    apply (add_le_add_left h _).trans
    unfold g
    push_cast
    exact le_of_eq (by ring)

#print axioms shift_nat
#print axioms shift_av
#print axioms shift_box
#print axioms vec_unit
#print axioms shift_vec
end Folk.Align
