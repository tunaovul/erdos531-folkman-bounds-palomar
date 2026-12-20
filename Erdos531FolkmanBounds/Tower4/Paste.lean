module

public import Erdos531FolkmanBounds.Tower4.LiftWindow

/-! REPORT7 §6 line 309. Combine child partitions on the selected
good windows, leave the other whole windows intact, and fill the ends. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {q H Z X B y : ℕ} {f : ℕ → ℝ} {u v e d : ℝ}

theorem window_ap (hq : 0 < q) (hz : 0 < Z) (y : ℕ) : AP (window q Z y) :=
  ⟨y,q,Z,hq,hz,rfl⟩

theorem paste (hq : 0 < q) (hz : 0 < Z) (long : X ≤ Z^B) (hv : 0 ≤ v) (he : 0 ≤ e)
    (loss : 2*(q:ℝ)*Z ≤ d*H)
    {A : Finset ℕ} (sub : A ⊆ kept q H Z) (many : u*H/6 ≤ A.card)
    (child : ∀ y ∈ A, Quota X B f (window q Z y) (v*Z) (e*Z)) :
    Quota X B f (Icc 1 H) (u/6*v*H) ((e+d)*H) := by
  obtain ⟨w,mw,count⟩ := pick_phase hz sub
  let S := starts q H Z w
  let T := S.biUnion (window q Z)
  have dis := disjoint_windows hq H Z w
  have inside : T ⊆ Icc 1 H := by
    intro i hi
    obtain ⟨y,hy,m⟩ := mem_biUnion.mp hi
    exact window_mem (mem_filter.mp hy).1 m
  have card : T.card = S.card*Z := by
    rw [show T = S.biUnion (window q Z) from rfl,card_biUnion dis]
    simp [window_card hq,S]
  have hI : (Icc 1 H).card = H := by simp
  have ts : (T.card:ℝ) ≤ H := by exact_mod_cast (card_le_card inside).trans_eq hI
  have tr : (T.card:ℝ) = S.card*(Z:ℝ) := by exact_mod_cast card
  have spare : (H:ℝ) ≤ T.card + d*H := by
    have t : (H:ℝ) ≤ S.card*(Z:ℝ)+2*q*Z := by exact_mod_cast starts_cover hq hz mw H
    linarith
  let a y := if y ∈ A then v*(Z:ℝ) else 0
  have win (y) (_ : y ∈ S) : Quota X B f (window q Z y) (a y) (e*Z) := by
    unfold a
    split
    · next m => exact child _ m
    exact (Quota.long (f := f) (B := B) (H := X) (window_ap hq hz y)
      (by rwa [window_card hq]) (abs_nonneg _)).weaken le_rfl (by positivity)
  have val : u/6*v*H ≤ ∑ y ∈ S, a y := by
    have k : (A.card:ℝ) ≤ Z*((A ∩ S).card:ℝ) := by exact_mod_cast count
    have eq : S.filter (fun y => y ∈ A) = A ∩ S := by ext y; simp [and_comm]
    unfold a
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (many.trans k) hv]
  have err : (∑ _y ∈ S, e*Z) + ((Icc 1 H).card:ℝ) ≤ (e+d)*H + T.card := by
    rw [sum_const,nsmul_eq_mul,hI]
    linarith [mul_le_mul_of_nonneg_left (tr.symm.le.trans ts) he]
  exact ((Quota.combine S (window q Z) a _ dis win).weaken val le_rfl).fill inside err

theorem first_layer (hq : 0 < q) (hz : 0 < Z) (long : X ≤ Z^B)
    (he : 0 ≤ e) (mean : v ≤ winBox f q y Z 1) (hf : ∀ i, |f i| ≤ 1) :
    Quota X B f (window q Z y) (v*Z) (e*Z) := by
  apply Quota.weaken _ le_rfl (by positivity : (0:ℝ) ≤ e*Z)
  apply Quota.long (window_ap hq hz y) (by rwa [window_card hq])
  have inj : Function.Injective (fun j => y+q*j) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel eq)
  rw [window,sum_image inj.injOn]
  rw [winBox_one] at mean
  let g j := f (y+q*j)
  have b : |avg (range Z) g| ≤ 1 := by
    rw [avg,card_range,abs_div,abs_of_pos (by positivity : (0:ℝ)<Z),div_le_iff₀ (by positivity),one_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (s := range Z) (fun i _ => hf _)).trans_eq (by simp)
  have c : v ≤ |avg (range Z) g| :=
    mean.trans (by rw [← sq_abs,sq]; exact mul_le_of_le_one_right (abs_nonneg _) b)
  rwa [avg,card_range,abs_div,abs_of_pos (by positivity : (0:ℝ)<Z),le_div_iff₀ (by positivity)] at c
#print axioms paste
#print axioms first_layer
end Folk
