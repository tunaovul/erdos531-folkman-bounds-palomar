module

public import Erdos531FolkmanBounds.Tower4.Packing

/-! REPORT7 §3.3, lines 152–156. A lower bound on the retained mass
of each good fibre suffices for all subsequent tests. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem pow_gap {r : ℝ} (hr : 0 < r) (small : r ≤ 1/2^30)
    {a b : ℕ} (ab : a < b) : 1000000 * r^b ≤ r^a := by
  have u : r ≤ 1 := by linarith
  have h : r^b ≤ r^(a+1) := pow_le_pow_of_le_one hr.le u ab
  rw [pow_succ] at h
  linarith [mul_le_mul_of_nonneg_left (show 1000000*r ≤ 1 by linarith)
    (pow_nonneg hr.le a)]

def region (L : ℕ) := box (19*L/10)
def core (P : Law Vertex) (h : ℤ) (a : Tor) (e : ℝ) :=
  (links P h).filter fun u => ‖dy u - a‖ ≤ e
def far (P : Law Vertex) (h : ℤ) (e : ℝ) :=
  (links P h ×ˢ links P h).filter fun u => e < ‖dy u.1 - dy u.2‖
def thick (P : Law Vertex) (L : ℕ) (r e : ℝ) (h : ℤ) (a : Tor) : Prop :=
  r^6/2 ≤ qMass P L (core P h a e)

theorem no_center {P : Law Vertex} {L : ℕ} {r e : ℝ} {h : ℤ}
    (hm : r^6 ≤ pairMass P L h) (bad : ¬∃ a, thick P L r e h a) :
    r^12/2 ≤ (L:ℝ)^2 * weigh (fun u => wt P u.1 * wt P u.2) (far P h e) := by
  rw [← links_mass] at hm
  let out (v : Link) := (links P h).filter fun u => e < ‖dy u - dy v‖
  have lower (v) : r^6/2 ≤ qMass P L (out v) := by
    have hc : qMass P L (core P h (dy v) e) < r^6/2 :=
      lt_of_not_ge fun t => bad ⟨_,t⟩
    have hd : qMass P L (core P h (dy v) e) + qMass P L (out v) =
        qMass P L (links P h) := by
      simp only [qMass, weigh, core, out, ← mul_add, ← not_le (a := ‖_‖)]
      rw [sum_filter_add_sum_filter_not]
    linarith
  calc
    _ = r^6/2 * r^6 := by ring
    _ ≤ r^6/2 * qMass P L (links P h) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (L:ℝ) * ∑ v ∈ links P h, r^6/2 * wt P v := by
      rw [← mul_sum, qMass, weigh]
      ring
    _ ≤ (L:ℝ) * ∑ v ∈ links P h, qMass P L (out v) * wt P v := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun v hv => ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (lower v) (wt_nn hv)
    _ = _ := by
      rw [sq,mul_assoc]
      congr 1
      simp only [qMass, weigh, far, out, sum_filter, sum_product, mul_assoc, sum_mul,
        ite_mul, zero_mul]
      rw [← mul_sum, sum_comm]

structure Centers (P : Law Vertex) (L : ℕ) (r e : ℝ) (β : ℤ → Tor) (F : Finset ℤ) : Prop where
  count : (F.card : ℝ) ≤ 2*r^100*L
  good : ∀ h ∈ region L, h ∉ F → thick P L r e h (β h)

theorem Projected.err {P : Law Vertex} {N L : ℕ} {r : ℝ} (proj : Projected N L r P)
    (m : ℕ) (hm : m ∈ ({3,4,6} : Finset ℕ)) :
    (L:ℝ) * config P m (errorAt (r⁻¹^8100/N)) ≤ r^200 := by
  apply le_trans _ (proj.vertical m hm)
  apply le_of_eq
  unfold config tuples
  congr 1
  apply sum_congr rfl
  intro z _
  unfold errorAt
  split <;> simp_all only [↓reduceIte]

theorem centers {P : Law Vertex} {N L : ℕ} {r : ℝ}
    (hr : 0 < r) (sm : r ≤ 1/2^30) (proj : Projected N L r P) :
    ∃ β F, Centers P L r (r⁻¹^8100/N) β F := by
  let e := r⁻¹^8100 / (N : ℝ)
  let A := (region L).filter fun h => pairMass P L h < r^6
  let B := (region L).filter fun h =>
    r^6 ≤ pairMass P L h ∧ ¬ ∃ a, thick P L r e h a
  have hb : (B.card : ℝ) * (r^12/2) ≤ (L:ℝ)*r^200 := by
    calc
      _ = ∑ _h ∈ B, r^12/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ h ∈ B, (L:ℝ)^2 * weigh (fun u => wt P u.1 * wt P u.2) (far P h e) := by
        exact sum_le_sum fun h mh =>
          no_center (mem_filter.mp mh).2.1 (mem_filter.mp mh).2.2
      _ ≤ (L:ℝ)^2 * config P 4 (errorAt e) := by
        apply pack4 B _ _ 0
        intro h _ u hu
        obtain ⟨m,d⟩ := mem_filter.mp hu
        rw [add_zero]
        exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,rfl,d⟩
      _ ≤ _ := by
        rw [sq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (proj.err 4 (by simp)) (Nat.cast_nonneg _)
  have bound : (B.card : ℝ) ≤ r^100 * L := by
    apply le_of_mul_le_mul_right _ (show 0 < r^12/2 by positivity)
    apply hb.trans
    have h : r^200 ≤ r^112/2 := by
      linarith [pow_gap hr sm (show 112 < 200 by decide), pow_pos hr 200]
    apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)).trans_eq
    ring
  have ex (h : ℤ) : ∃ a, h ∈ region L → h ∉ A ∪ B → thick P L r e h a := by
    by_cases ok : h ∈ region L ∧ h ∉ A ∪ B
    · have m : r^6 ≤ pairMass P L h := le_of_not_gt fun hm =>
        ok.2 (mem_union_left _ (mem_filter.mpr ⟨ok.1,hm⟩))
      have hh : ∃ a, thick P L r e h a := by
        by_contra hx
        exact ok.2 (mem_union_right _ (mem_filter.mpr ⟨ok.1,m,hx⟩))
      obtain ⟨a,ha⟩ := hh
      exact ⟨a, fun _ _ => ha⟩
    exact ⟨0,fun m n => (ok ⟨m,n⟩).elim⟩
  choose β hβ using ex
  refine ⟨β,A ∪ B,?_,hβ⟩
  have hA : (A.card : ℝ) ≤ r^100 * L := proj.pairs
  linarith [union_card A B]
#print axioms centers
end Folk
