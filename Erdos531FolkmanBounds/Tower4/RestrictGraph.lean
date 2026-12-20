module

public import Erdos531FolkmanBounds.Tower4.Fibers

/-! REPORT7 §3.1 line 125. Undo rounding and assemble all of §3. -/

@[expose] public section

open Finset
open scoped Pointwise
namespace Folk

theorem sum_in {ι : Type} (I : Finset ι) {A : Finset Vertex} {z : ι → Vertex}
    (hz : ∀ i, z i ∈ A) : ∑ i ∈ I, z i ∈ I.card • A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [card_insert_of_notMem h,succ_nsmul,sum_insert h,add_comm]
    exact add_mem_add (hz i) ih

theorem signs_neg (m : ℕ) (i : Fin m) (h : sign m i ≠ 1) : sign m i = -1 := by
  unfold sign at *
  split <;> simp_all

theorem signed_mem {m : ℕ} (A : Finset Vertex) (z : Fin m → Vertex) (hz : ∀ i, z i ∈ A) :
    let p (i : Fin m) := sign m i = 1
    signedSum z ∈ (univ.filter p).card • A - (univ.filter fun i => ¬p i).card • A := by
  intro p
  have eq : signedSum z = (∑ i with p i, z i) - ∑ i with ¬p i, z i := by
    rw [signedSum,← sum_filter_add_sum_filter_not univ p,sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [show sign m i = 1 from (mem_filter.mp hi).2,one_smul]
    apply sum_congr rfl
    intro i hi
    rw [signs_neg m i (mem_filter.mp hi).2,neg_one_smul]
  rw [eq]
  exact sub_mem_sub (sum_in _ hz) (sum_in _ hz)

theorem snap_sum_close {m N : ℕ} (hm : m ≤ 6) (hn : 0 < N) (z : Fin m → Vertex) :
    ‖(signedSum z).2 - (signedSum (fun i => snap N (z i))).2‖ ≤ 6/(N:ℝ) := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  rw [signedSum,signedSum,Prod.snd_sum,Prod.snd_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin m, (1:ℝ)/N := by
      apply sum_le_sum
      intro i _
      simp only [Prod.smul_snd,snap]
      have d := rounded_dist hn (z i).2
      rw [le_div_iff₀ n]
      unfold sign
      split
      · rw [one_smul,one_smul]; linarith
      rw [neg_one_smul,neg_one_smul,← neg_sub',norm_neg]
      linarith
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm) n.le

theorem coverGoal : CoverGoal := by
  intro W N r t hl P rich m hm
  have hn : 0 < N := by
    have u := t.pos
    have v := lt_of_lt_of_le (by positivity) t.large
    exact_mod_cast v
  let A := P.supp.image (snap N)
  let p (i : Fin m) := sign m i = 1
  let j := (univ.filter p).card
  let l := (univ.filter fun i => ¬p i).card
  have size : m ≤ 6 := by simp at hm; omega
  have jl : j+l ≤ 6 := by
    unfold j l
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    exact size
  refine ⟨fiber (j • A - l • A),rich_fiber hn t.pos t.small rich j l jl,?_⟩
  intro z hz sum
  let w (i : Fin m) := snap N (z i)
  have hw : ∀ i, w i ∈ A := fun i => mem_image_of_mem _ (hz i)
  have x : (signedSum w).1 = 0 := by
    simpa only [signedSum,w,snap,Prod.fst_sum,Prod.smul_fst] using sum
  exact ⟨(signedSum w).2,mem_image.mpr ⟨signedSum w,mem_filter.mpr ⟨signed_mem A w hw,x⟩,
    rfl⟩,snap_sum_close size hn z⟩

theorem restrictGraph : RestrictGraph := restrict_of_cover coverGoal
theorem section3 : Section3 := section3_of_restriction restrictGraph
#print axioms restrictGraph
#print axioms section3
end Folk
