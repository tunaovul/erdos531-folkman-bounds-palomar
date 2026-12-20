module

public import Erdos531FolkmanBounds.Tower4.Six

/-! REPORT7 §3.3 line 175. Count all consecutive good differences in
[-L,L], without requiring that the difference 1 itself be good. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem consecutive {L : ℕ} {E : Finset ℤ} (few : 2 * E.card ≤ L) :
    ∃ I : Finset ℤ, L ≤ I.card ∧
      ∀ h ∈ I, h ∈ box L ∧ h ∉ E ∧ h+1 ∈ box L ∧ h+1 ∉ E := by
  let B := insert (L:ℤ) (E ∪ shiftSet E (-1))
  have b : B.card ≤ 1+2*E.card := by
    have t : (shiftSet E (-1)).card ≤ E.card := card_image_le
    have i := card_insert_le (L:ℤ) (E ∪ shiftSet E (-1))
    unfold B
    have u := card_union_le E (shiftSet E (-1))
    omega
  refine ⟨box L \ B, ?_, ?_⟩
  · have t := le_card_sdiff (t := box L) (s := B)
    rw [box_card] at t
    omega
  intro h hh
  obtain ⟨mh,m⟩ := mem_sdiff.mp hh
  simp only [B,mem_insert,mem_union,not_or] at m
  refine ⟨mh,m.2.1,?_,fun bad => m.2.2 (mem_image.mpr ⟨h+1,bad,by simp⟩)⟩
  rw [box,mem_Icc] at mh ⊢
  omega

def offsetArc (a : Tor) (t : ℝ) (z : Vertex) := z.1 = 1 ∧ ‖z.2-a‖ ≤ t

theorem offset {P : Law Vertex} {L : ℕ} {r e : ℝ} {a : Tor} {E : Finset ℤ}
    (hl : 0 < L) (hr : 0 < r) (sm : r ≤ 1/2^30) (al : Aligned P L r e a E) :
    r^12/4 ≤ (L:ℝ) * config P 4 (offsetArc a (218*e)) := by
  have pos : (0:ℝ) < L := by exact_mod_cast hl
  have few : 2 * E.card ≤ L := by
    have h : 4*r^60 ≤ 1 := by
      have t := pow_gap hr sm (show 0 < 60 by decide)
      rw [pow_zero] at t
      linarith [pow_pos hr 60]
    have : 2 * (E.card : ℝ) ≤ L := by
      linarith [al.few,mul_le_mul_of_nonneg_right h pos.le]
    exact_mod_cast this
  obtain ⟨I,hi,ok⟩ := consecutive few
  let S (h : ℤ) := core P h (h • a) (109*e)
  let J (h : ℤ) := S (h+1) ×ˢ S h
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (I.card:ℝ) * (r^12/4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    _ = ∑ _h ∈ I, r^12/4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ h ∈ I, (L:ℝ)^2 * weigh (fun u => wt P u.1 * wt P u.2) (J h) := by
      apply sum_le_sum
      intro h mh
      obtain ⟨m,n,m',n'⟩ := ok h mh
      have u : r^6/2 ≤ qMass P L (S (h+1)) := al.good _ m' n'
      have v : r^6/2 ≤ qMass P L (S h) := al.good _ m n
      have t := mul_le_mul u v (by positivity) ((by positivity : 0 ≤ r^6/2).trans u)
      unfold J
      rw [weigh_prod]
      unfold qMass at t
      linarith
    _ ≤ (L:ℝ)^2 * config P 4 (offsetArc a (218*e)) := by
      apply pack4 I J _ 1
      intro h _ u mu
      obtain ⟨m,n⟩ := mem_product.mp mu
      obtain ⟨b,c⟩ := mem_filter.mp m
      obtain ⟨d,f⟩ := mem_filter.mp n
      refine ⟨b,d,rfl,?_⟩
      have t := (norm_sub_le _ _).trans (add_le_add c f)
      rw [add_smul,one_smul,show dy u.1 - (h • a + a) - (dy u.2 - h • a) =
        dy u.1 - dy u.2 - a by abel] at t
      change ‖dy u.1 - dy u.2 - a‖ ≤ 218*e
      linarith
    _ = _ := by ring
#print axioms offset
end Folk
