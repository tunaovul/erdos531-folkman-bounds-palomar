module

public import Erdos531FolkmanBounds.Tower3.MomentLast

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {L H K m a y : ℕ}

theorem edges (H l r : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i ∈ range H, f i ≤ 1) (hg : ∀ i ∈ range H, 0 ≤ g i)
    (ok : ∀ i, l ≤ i → i+r < H → f i ≤ g i) :
    avg (range H) f ≤ avg (range H) g + (l+(r:ℝ))/H := by
  let S := range l ∪ Ico (H-r) H
  have t (i) (hi : i ∈ range H) : f i ≤ g i + if i ∈ S then 1 else 0 := by
    split
    · exact (hf i hi).trans (le_add_of_nonneg_left (hg i hi))
    next h =>
      simp only [S,mem_union,mem_range,mem_Ico] at h
      rw [mem_range] at hi
      rw [add_zero]; exact ok i (by omega) (by omega)
  rw [avg,avg,card_range,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum t).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply add_le_add le_rfl
  have b : ((range H).filter (fun i => i ∈ S)).card ≤ l+r := by
    apply (card_le_card (show (range H).filter (fun i => i ∈ S) ⊆ S from
      fun i hi => (mem_filter.mp hi).2)).trans
    apply (card_union_le _ _).trans
    rw [card_range,Nat.card_Ico]; omega
  exact_mod_cast b

theorem subset_bound {x : Tup m} (hx : ∀ i, x i ∈ box K) (s : Finset (Fin m)) :
    |∑ i ∈ s, x i| ≤ ↑(m*K:ℕ) := by
  apply (abs_sum_le_sum_abs ..).trans
  have u := sum_le_sum (s := s) (fun i _ => abs_le.mpr (mem_Icc.mp (hx i)))
  rw [sum_const,nsmul_eq_mul] at u
  apply u.trans
  exact_mod_cast Nat.mul_le_mul_right K (card_le_univ s |>.trans_eq (Fintype.card_fin m))

variable [NeZero L] {f : ZMod L → ℝ}

def cut (f : ZMod L → ℝ) (a H y : ℕ) (i : ZMod H) := f ↑(y+a*i.val)

theorem cut_colour (h : Colour f) (a H y : ℕ) : Colour (cut f a H y) := fun i => h _

variable [NeZero H]

theorem cut_vertex (f : ZMod L → ℝ) (a y : ℕ) (x : Tup m)
    (hx : ∀ i, x i ∈ box K) (i : ℕ) (lo : m*K ≤ i) (hi : i+m*K < H) :
    face f a x ↑(y+a*i) =
      vertices (cut f a H y) (fun j => (x j : ZMod H)) i := by
  unfold face vertices
  apply prod_congr rfl
  intro s _
  let z := (i:ℤ)+∑ j ∈ s, x j
  have b := abs_le.mp (subset_bound hx s)
  have p : 0 ≤ z := by unfold z; omega
  have u : z.toNat < H := by unfold z; omega
  have e : (i:ZMod H)+∑ j ∈ s, (x j : ZMod H) = (z.toNat : ZMod H) := by
    rw [← Int.cast_natCast (R := ZMod H) z.toNat,Int.toNat_of_nonneg p]
    simp [z]
  rw [cut,e,ZMod.val_natCast_of_lt u]
  apply congrArg f
  simp only [mulTuple,Int.cast_mul,Int.cast_natCast,← mul_sum,Nat.cast_add,Nat.cast_mul]
  rw [← Int.cast_natCast (R := ZMod L) z.toNat,Int.toNat_of_nonneg p]
  simp only [z,Int.cast_add,Int.cast_sum,Int.cast_natCast]
  ring

theorem inside_range (h : Colour f) (a H y : ℕ) (hh : 0 < H) (x : Tup m) :
    0 ≤ inside f a H y x ∧ inside f a H y x ≤ 1 := by
  have p := nonempty_range_iff.mpr hh.ne'
  exact ⟨le_avg p (fun i _ => (h.vertices _ _).1),avg_le p (fun i _ => (h.vertices _ _).2)⟩

theorem cut_sq (h : Colour f) (a y : ℕ) (x : Tup m) (hx : ∀ i, x i ∈ box K)
    {e : ℝ} (fit : (K:ℝ) ≤ e*H) :
    (inside f a H y x)^2 ≤ (W (cut f a H y) x)^2 + 4*m*e := by
  have hh := NeZero.pos H
  have le : inside f a H y x ≤ W (cut f a H y) x + 2*m*e := by
    rw [W,faceMean,cyc_range]
    apply (edges H (m*K) (m*K) _ _ (fun i _ => (h.vertices _ _).2)
      (fun i _ => ((cut_colour h a H y).vertices _ _).1)
      (fun i lo hi => (cut_vertex f a y x hx i lo hi).le)).trans
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg (α := ℝ) m)]
  have b := inside_range h a H y hh x
  have c := (cut_colour h a H y).range x
  have pos := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg K).trans fit)
    (by positivity : (0:ℝ) < H)
  nlinarith [mul_nonneg (show 0 ≤ W (cut f a H y) x + 2*m*e - inside f a H y x by linarith)
    (add_nonneg b.1 c.1),mul_le_mul_of_nonneg_left (add_le_add b.2 c.2)
      (by positivity : (0:ℝ) ≤ m*e)]

#print axioms edges
#print axioms subset_bound
#print axioms cut_colour
#print axioms cut_vertex
#print axioms inside_range
#print axioms cut_sq
end Folk.Moment
