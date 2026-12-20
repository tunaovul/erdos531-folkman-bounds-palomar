module

public import Erdos531FolkmanBounds.Tower3.MomentBoundary

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


variable {L m H K a k : ℕ} [NeZero L] [NeZero H] {f : ZMod L → ℝ}

theorem raw_range (h : Colour f) (m : ℕ) (a : ℤ) (p : ℕ) (hk : 0 < K) :
    0 ≤ raw f m a K p ∧ raw f m a K p ≤ 1 := by
  exact ⟨(vec_const m hk (0:ℝ)).symm.le.trans (vec_mono fun _ => pow_nonneg (h.range _).1 _),
    (vec_mono fun _ => pow_le_one₀ (h.range _).1 (h.range _).2).trans_eq (vec_const _ hk _)⟩

theorem reduce_first (h : Colour f) (hk : 0 < K) (mk : m+1 ≤ k)
    {e : ℝ} (he : 0 ≤ e) (small : e ≤ 1) (fit : (K:ℝ) ≤ e*H)
    (width : (a:ℝ)*H ≤ e*L) :
    ∃ y : ℕ, y+a*H ≤ L ∧
      raw f (m+1) a H 1 ≤ raw (cut f a H y) m 1 K 2 + 10*k*e := by
  have hh := NeZero.pos H
  have hl := NeZero.pos L
  have al : a*H ≤ L := by
    exact_mod_cast width.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) small)
  let G y := raw (cut f a H y) m 1 K 2
  obtain ⟨y,hy,best⟩ := exists_max_image (range (L-a*H+1)) G ⟨0,by simp⟩
  rw [mem_range] at hy
  refine ⟨y,by omega,?_⟩
  let F y := vecAv K fun x : Tup m => (inside f a H y x)^2
  have bound (z) (_ : z ∈ range L) : F z ≤ 1 := by
    apply le_trans _ (vec_const m hk (1:ℝ)).le
    exact vec_mono fun x => pow_le_one₀ (inside_range h a H z hh x).1
      (inside_range h a H z hh x).2
  have pos : 0 ≤ G y + 4*m*e :=
    add_nonneg (raw_range (cut_colour h a H y) m 1 2 hk).1 (by positivity)
  have ok (z : ℕ) (_ : 0 ≤ z) (hz : z+a*H < L) : F z ≤ G y + 4*m*e := by
    apply le_trans _ (add_le_add (best z (mem_range.mpr (by omega))) le_rfl)
    unfold G raw
    have eq (x : Tup m) : mulTuple 1 x = x := by ext; simp [mulTuple]
    simp only [eq]
    rw [← vec_const m hk (4*m*e),← vec_add]
    exact vec_mono_box (cut_sq h a z · · fit)
  have v := edges L 0 (a*H) F (fun _ => G y + 4*m*e) bound (fun _ _ => pos) ok
  rw [avg_const (nonempty_range_iff.mpr hl.ne'),Nat.cast_zero,zero_add,Nat.cast_mul] at v
  have w : (a:ℝ)*H/L ≤ e := (div_le_iff₀ (by positivity)).mpr width
  apply (shrink_tail (m := m) h a hh hk he fit).trans
  change avg (range L) F + _ ≤ G y + _
  have t := mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ k by exact_mod_cast mk) he
  linarith only [v,w,t,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) he]

#print axioms raw_range
#print axioms reduce_first
end Folk.Moment
