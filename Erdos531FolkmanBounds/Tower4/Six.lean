module

public import Erdos531FolkmanBounds.Tower4.Centers

/-! REPORT7 §3.3, six-vertex test and equation (6). -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem six_far {a b c u v w : Tor} {e : ℝ} (h : 4*e < ‖a+b-c‖)
    (hu : ‖u-a‖ ≤ e) (hv : ‖v-b‖ ≤ e) (hw : ‖w-c‖ ≤ e) :
    e < ‖u+v-w‖ := by
  have hb := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hu hv)) hw)
  have t := norm_sub_le (u+v-w) (u-a+(v-b)-(w-c))
  rw [show u+v-w-(u-a+(v-b)-(w-c)) = a+b-c by abel] at t
  linarith

theorem six_bound {P : Law Vertex} {L : ℕ} {r e : ℝ} {β : ℤ → Tor}
    (hr : 0 < r) (sm : r ≤ 1/2^30) (herr : (L:ℝ) * config P 6 (errorAt e) ≤ r^200)
    (I : Finset (ℤ × ℤ))
    (hI : ∀ i ∈ I, thick P L r e i.1 (β i.1) ∧ thick P L r e i.2 (β i.2) ∧
      thick P L r e (i.1+i.2) (β (i.1+i.2)) ∧ 4*e < ‖β i.1 + β i.2 - β (i.1+i.2)‖) :
    (I.card : ℝ) ≤ r^71 * L^2 := by
  let S (h : ℤ) := core P h (β h) e
  have h : (I.card : ℝ) * (r^18/8) ≤ (L:ℝ)^2 * r^200 := by
    calc
      _ = ∑ _i ∈ I, r^6/2 * (r^6/2) * (r^6/2) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ I, qMass P L (S i.1) * qMass P L (S i.2) * qMass P L (S (i.1+i.2)) := by
        apply sum_le_sum
        intro i mi
        obtain ⟨a,b,c,-⟩ := hI i mi
        unfold thick at a b c
        have : 0 ≤ r^6/2 := by positivity
        exact mul_le_mul (mul_le_mul a b this (this.trans a)) c
          this (mul_nonneg (this.trans a) (this.trans b))
      _ ≤ (L:ℝ)^3 * config P 6 (errorAt e) := by
        apply pack6 I S (fun _ => filter_subset _ _)
        intro i mi _ a _ b _ c
        exact six_far (hI i mi).2.2.2 (mem_filter.mp a).2 (mem_filter.mp b).2 (mem_filter.mp c).2
      _ ≤ _ := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left herr (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0 < r^18/8 by positivity)
  have g : r^200 ≤ r^89/8 := by
    linarith [pow_gap hr sm (show 89 < 200 by decide), pow_pos hr 200]
  apply (h.trans (mul_le_mul_of_nonneg_left g (sq_nonneg _))).trans_eq
  ring

theorem six_test {P : Law Vertex} {L : ℕ} (hl : 0 < L) {r e : ℝ} {β : ℤ → Tor}
    {F : Finset ℤ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (herr : (L:ℝ) * config P 6 (errorAt e) ≤ r^200) (cent : Centers P L r e β F) :
    ∃ B, (B.card : ℝ) ≤ r^70 * L^2 ∧ AlmostAdd β L (4*e) B := by
  let R := region L
  let I := (R ×ˢ R).filter fun i => thick P L r e i.1 (β i.1) ∧ thick P L r e i.2 (β i.2) ∧
    thick P L r e (i.1+i.2) (β (i.1+i.2)) ∧ 4*e < ‖β i.1 + β i.2 - β (i.1+i.2)‖
  let J := (R ×ˢ F).image fun p => (p.1,p.2-p.1)
  have bound : (I.card : ℝ) ≤ r^71 * L^2 :=
    six_bound (β := β) hr sm herr I (fun _ m => (mem_filter.mp m).2)
  refine ⟨I ∪ (F ×ˢ R) ∪ (R ×ˢ F) ∪ J,?_,?_⟩
  · have hc : (R.card : ℝ) ≤ 5*L := by
      have : R.card ≤ 5*L := by unfold R region; rw [box_card]; omega
      exact_mod_cast this
    have raw : (I ∪ (F ×ˢ R) ∪ (R ×ˢ F) ∪ J).card ≤ I.card + 3*F.card*R.card := by
      have hc₁ := card_union_le I (F ×ˢ R)
      have hc₂ := card_union_le (I ∪ (F ×ˢ R)) (R ×ˢ F)
      have hc₃ := card_union_le (I ∪ (F ×ˢ R) ∪ (R ×ˢ F)) J
      have hj : J.card ≤ (R ×ˢ F).card := card_image_le
      rw [card_product] at hc₁ hc₂ hj
      rw [mul_comm R.card] at hc₂ hj
      rw [mul_assoc]
      omega
    apply le_trans (show _ ≤ (I.card : ℝ) + 3*F.card*R.card by exact_mod_cast raw)
    have hprod := mul_le_mul cent.count hc (Nat.cast_nonneg _) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (pow_gap hr sm (show 70 < 71 by decide))
      (sq_nonneg (L:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right (pow_gap hr sm (show 70 < 100 by decide))
      (sq_nonneg (L:ℝ))
    linarith [mul_nonneg (pow_nonneg hr.le 70) (sq_nonneg (L:ℝ))]
  intro i j hi hj hij good
  simp only [mem_union,not_or,mem_product] at good
  have ni : i ∉ F := fun m => good.1.1.2 ⟨m,hj⟩
  have nj : j ∉ F := fun m => good.1.2 ⟨hi,m⟩
  have nij : i+j ∉ F := fun m =>
    good.2 (mem_image.mpr ⟨(i,i+j), mem_product.mpr ⟨hi,m⟩, by simp⟩)
  exact le_of_not_gt fun bad => good.1.1.1 (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,
    cent.good i hi ni, cent.good j hj nj, cent.good _ hij nij, bad⟩)

structure Aligned (P : Law Vertex) (L : ℕ) (r e : ℝ) (a : Tor) (E : Finset ℤ) : Prop where
  few : (E.card : ℝ) ≤ 2*r^60*L
  good : ∀ h ∈ box L, h ∉ E → thick P L r (109*e) h (h • a)

theorem align {N L : ℕ} (hl : 0 < L) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {P : Law Vertex} (proj : Projected N L r P) (tiny : 192*(r⁻¹^8100/N) < 1) :
    ∃ a E, Aligned P L r (r⁻¹^8100/N) a E := by
  obtain ⟨β,F,hf⟩ := centers hr sm proj
  obtain ⟨B,hb,ha⟩ := six_test hl hr sm (proj.err 6 (by simp)) hf
  obtain ⟨a,E,he,fit⟩ := linearize hl hr sm tiny hb ha
  refine ⟨a,E ∪ F,?_,?_⟩
  · have c := mul_le_mul_of_nonneg_right (pow_gap hr sm (show 60 < 100 by decide))
      (Nat.cast_nonneg L)
    linarith [union_card E F,hf.count,mul_nonneg (pow_nonneg hr.le 100) (Nat.cast_nonneg L)]
  intro h mh ok
  have h₁ := fit h mh (fun m => ok (mem_union_left _ m))
  have h₂ := hf.good h (by simp only [region,box,mem_Icc] at *; omega)
    (fun m => ok (mem_union_right _ m))
  apply le_trans h₂
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨m,k⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨m,?_⟩
    have t := (norm_add_le _ _).trans (add_le_add k h₁)
    rw [sub_add_sub_cancel] at t
    linarith
  exact fun u hu _ => wt_nn (mem_filter.mp hu).1
#print axioms align
end Folk
