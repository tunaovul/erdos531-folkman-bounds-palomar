module

public import Erdos531FolkmanBounds.Tower3.AlignWalk

/-! Rounded support and cardinality estimates for the Cauchy–Schwarz step.
It suffices to bound 6A since the two sums use the same six auxiliaries. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

open scoped Pointwise
variable {H X₀ : ℕ} {r : ℝ} {S : Slice} {hh : 0 < H} {P : Law Vertex}

def cutoff (X₀ : ℕ) := (2*X₀)^1000

theorem cutoff_tol (X₀ : ℕ) : tol (cutoff X₀) = rate X₀^1000 := by
  unfold tol cutoff rate
  rw [div_pow,one_pow]
  push_cast
  rfl

def roundedSet (H : ℕ) (P : Law Vertex) := P.supp.image (snap H)

theorem rounded_lower (ret : S.Retained hh r P) (hr : 0 < r) (sm : r ≤ 1/2^30) :
    r^3*H ≤ ((roundedSet H P).card : ℝ) := by
  let A := roundedSet H P
  have b : total P ≤ ∑ _v ∈ A, (1:ℝ)/H := by
    rw [total,Law.mass]
    simp only [ite_true]
    rw [← sum_fiberwise_of_maps_to (g := snap H) (t := A)
      (fun z hz => mem_image_of_mem _ hz)]
    apply sum_le_sum
    intro v _
    apply le_trans _ (ret.bound v.1)
    rw [sum_filter,row,Law.mass]
    apply sum_le_sum
    intro z hz
    split
    · next h =>
      have a := congrArg Prod.fst h
      change z.1 = v.1 at a
      rw [ite_eq_left a]
    split
    · exact P.nn _ hz
    exact le_rfl
  rw [sum_const,nsmul_eq_mul,mul_one_div] at b
  apply (le_div_iff₀ (by positivity : (0:ℝ) < H)).mp
  exact le_trans (by linarith only [pow_gap hr sm (by decide : 2 < 3),pow_pos hr 3])
    (ret.large.trans b)

theorem rounded_four (big : 2^30 ≤ X₀) (ret : S.Retained hh (rate X₀) P)
    (d : Vertex) (hd : d ∈ roundedSet H P - roundedSet H P) :
    rate X₀^810 ≤ H * atom (four S.base hh (cutoff X₀)) d := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hd
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  have h : 12 ≤ cutoff X₀ :=
    (by omega : 12 ≤ 2*X₀).trans (Nat.le_self_pow (by decide) _)
  have t := (ret.rich v hv w hw).trans (walks S.base hh h (S.row_bound hh)
    (S.in_box hh) v w (ret.sub hv) (ret.sub hw))
  rw [cutoff_tol] at t
  have hr := rate_pos big
  have sm := rate_small big
  have gap : 1000000000*(rate X₀)^810 ≤ (rate X₀)^804 := by
    have a := pow_gap hr sm (by decide : 804 < 805)
    have b := pow_gap hr sm (by decide : 805 < 810)
    linarith only [a,b,pow_pos hr 810]
  linarith only [gap,t,pow_gap hr sm (by decide : 810 < 1000),pow_pos hr 810]

theorem rounded_difference (big : 2^30 ≤ X₀) (ret : S.Retained hh (rate X₀) P) :
    (((roundedSet H P - roundedSet H P).card):ℝ) ≤ (rate X₀)⁻¹^810*H := by
  have hr := rate_pos big
  have t := sum_le_sum (rounded_four big ret)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at t
  have b := t.trans (mul_le_of_le_one_right (Nat.cast_nonneg H) (atom_total _ _))
  rw [inv_pow,inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr b

theorem six_bound {A : Finset Vertex} (hr : 0 < r)
    (h : 0 < H) (lo : r^3*H ≤ (A.card:ℝ)) (hi : ((A-A).card:ℝ) ≤ r⁻¹^810*H) :
    ((6 • A).card:ℝ) ≤ r⁻¹^5688*H := by
  have pos : (0:ℝ) < A.card := lt_of_lt_of_le (by positivity) lo
  have ne := card_pos.mp (by exact_mod_cast pos : 0 < A.card)
  have c : (A.card:ℝ) ≤ ((A-A).card:ℝ) := by
    obtain ⟨z,hz⟩ := ne
    have t := card_le_card_of_injOn (s := A) (t := A-A) (fun x => x-z)
      (fun _ hx => sub_mem_sub hx hz) (fun _ _ _ _ e => sub_left_inj.mp e)
    exact_mod_cast t
  have k : ((A-A).card:ℝ)/A.card ≤ r⁻¹^813 := by
    rw [div_le_iff₀ pos]
    apply hi.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ r⁻¹^813))
    rw [← mul_assoc,show r⁻¹^813 = r⁻¹^810*r⁻¹^3 by rw [← pow_add],
      mul_assoc,inv_pow r 3,mul_assoc,inv_mul_cancel_left₀ (by positivity)]
  have pl := (NNRat.cast_le (K := ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_sub ne A 6)
  simp only [NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast] at pl
  apply pl.trans
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) k 6) (c.trans hi)
    (by positivity) (by positivity)).trans_eq
  rw [← pow_mul,← mul_assoc,← pow_add]

#print axioms cutoff_tol
#print axioms rounded_lower
#print axioms rounded_four
#print axioms rounded_difference
#print axioms six_bound
end Folk.Align
