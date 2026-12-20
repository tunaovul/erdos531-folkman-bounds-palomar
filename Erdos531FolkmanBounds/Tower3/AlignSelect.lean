module

public import Erdos531FolkmanBounds.Tower3.AlignSlice

/-! Full anchored samples, with progress measured on the residual set only. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

namespace Slice
variable {H : ℕ} {r : ℝ} (S : Slice)

structure Retained (S : Slice) (hh : 0 < H) (r : ℝ) (P : Law Vertex) : Prop where
  large : r^2/2 ≤ total P
  sub : P.supp ⊆ (S.law hh).supp
  dom : ∀ z ∈ P.supp, P.wt z ≤ (S.law hh).wt z
  anchor : ∃ v, (∀ p, P.mass p ≤ (star S.base hh (S.law hh) v).mass p) ∧
    total (star S.base hh (S.law hh) v) ≤ total P + r^160
  rich : ∀ z ∈ P.supp, ∀ w ∈ P.supp, r^804 ≤ paths (S.base.B H) (S.law hh) z w

theorem select_anchor (hh : 0 < H) (hr : 0 < r) (sm : r ≤ 1/2^30) (p : Vertex → Prop)
    (high : 2*r ≤ ((S.law hh).cut p).ev (S.J H)) :
    ∃ v, r^2 ≤ (star S.base hh (S.law hh) v).mass p ∧
      (star S.base hh (S.law hh) v).ev
        (degree (S.base.B H) (S.law hh) r (star S.base hh (S.law hh) v)) ≤ r^300 := by
  let M := S.law hh
  let A v := star S.base hh M v
  let d v := (A v).ev (degree (S.base.B H) M r (A v))
  have good : 4*r^2 ≤ M.ev (fun v => (A v).mass p) := S.pairs hh hr p high
  have bad : M.ev d ≤ r^400 := bad_average _ _ _ _
  have ex : ∃ v ∈ M.supp, r^2 < (A v).mass p - (r^300)⁻¹ * d v := by
    by_contra! h
    have u : M.ev (fun v => (A v).mass p - (r^300)⁻¹ * d v) ≤ r^2 :=
      M.sum_le (sq_nonneg r) h
    rw [Law.ev_sub,Law.ev_mul] at u
    have b := mul_le_mul_of_nonneg_left bad (by positivity : 0 ≤ (r^300)⁻¹)
    rw [show r^400 = r^300*r^100 by rw [← pow_add],inv_mul_cancel_left₀ (by positivity)] at b
    linarith only [good,u,b,pow_gap hr sm (by decide : 2 < 100),sq_pos_of_pos hr]
  obtain ⟨v,_,h⟩ := ex
  have pos : 0 ≤ d v := Law.ev_nn _ fun _ _ => Law.mass_nn _ _
  have b := (A v).mass_le_one p
  have c : (r^300)⁻¹ * d v ≤ 1 := by linarith only [b,h,sq_nonneg r]
  rw [inv_mul_le_iff₀ (by positivity),mul_one] at c
  exact ⟨v,le_trans h.le (sub_le_self _ (by positivity)),c⟩

theorem select (hh : 0 < H) (hr : 0 < r) (sm : r ≤ 1/2^30) (p : Vertex → Prop)
    (high : 2*r ≤ ((S.law hh).cut p).ev (S.J H)) :
    ∃ P, S.Retained hh r P ∧ r^2/2 ≤ P.mass p := by
  obtain ⟨v,hv,bad⟩ := S.select_anchor hh hr sm p high
  let M := S.law hh
  let A := star S.base hh M v
  let d := degree (S.base.B H) M r A
  let P := A.cut fun z => d z ≤ r^140
  have cost (q) : A.mass q ≤ P.mass q + r^160 := trim_cost hr (d := d)
    (fun _ => A.mass_nn _) bad q
  have a : r^2 ≤ A.mass p := hv
  have b : r^2/2 ≤ P.mass p := by
    linarith only [cost p,a,pow_gap hr sm (by decide : 2 < 160),sq_nonneg r]
  have ss : P.supp ⊆ M.supp := filter_subset _ _
  refine ⟨P,⟨b.trans (P.mass_mono fun _ _ => trivial),ss,?_,⟨v,?_,cost _⟩,?_⟩,b⟩
  · exact fun z hz => mul_le_of_le_one_right (M.nn _ (ss hz)) (S.base.B_le hh _)
  · intro q
    rw [← Law.ev_ind,← Law.ev_ind]
    exact A.cut_le _ fun _ => by split <;> simp
  · have big : r^2 ≤ total A := a.trans (A.mass_mono fun _ _ => trivial)
    exact fun _ hz _ hw => paths_lower hr sm hh M v big (mem_filter.mp hz).2 (mem_filter.mp hw).2

def remaining (A : Family) (v : Vertex) := outside A v.1 v.2

theorem progress {P : Law Vertex} {hh : 0 < H} (ret : S.Retained hh r P) (A : Family) :
    (S.law hh).mass (remaining (insert (↑P.supp : Set Vertex) A)) +
      P.mass (remaining A) ≤ (S.law hh).mass (remaining A) := by
  let M := S.law hh
  have ext : P.mass (remaining A) ≤
      ∑ z ∈ M.supp, if remaining A z ∧ z ∈ P.supp then M.wt z else 0 := by
    apply le_trans (b := ∑ z ∈ P.supp, if remaining A z ∧ z ∈ P.supp then M.wt z else 0)
    · apply sum_le_sum
      intro z hz
      by_cases h : remaining A z
      · simpa [h,hz] using ret.dom z hz
      simp [h]
    exact sum_le_sum_of_subset_of_nonneg ret.sub (fun z hz _ => by split; exact M.nn _ hz; simp)
  apply (add_le_add_right ext _).trans
  change M.mass _ + _ ≤ M.mass _
  rw [Law.mass,Law.mass,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have eq : remaining (insert (↑P.supp : Set Vertex) A) z ↔ z ∉ P.supp ∧ remaining A z := by
    simp [remaining,outside]
  by_cases h : remaining A z <;> by_cases hs : z ∈ P.supp <;> simp [eq,h,hs]

theorem iterate (hh : 0 < H) (hr : 0 < r) (sm : r ≤ 1/2^30) (n : ℕ) :
    ∃ A : Family, A.card ≤ n ∧
      (∀ B ∈ A, ∃ P, S.Retained hh r P ∧ B = (↑P.supp : Set Vertex)) ∧
      (((S.law hh).cut (remaining A)).ev (S.J H) ≤ 2*r ∨
        (S.law hh).mass (remaining A) + n*(r^2/2) ≤ 1) := by
  induction n with
  | zero =>
    refine ⟨∅,by simp,by simp,Or.inr ?_⟩
    simpa using (S.law hh).mass_le_one (remaining ∅)
  | succ n ih =>
    obtain ⟨A,size,good,step⟩ := ih
    by_cases h : ((S.law hh).cut (remaining A)).ev (S.J H) ≤ 2*r
    · exact ⟨A,size.trans (Nat.le_succ _),good,Or.inl h⟩
    obtain ⟨P,ret,large⟩ := S.select hh hr sm _ (le_of_not_ge h)
    refine ⟨insert (↑P.supp : Set Vertex) A,
      (card_insert_le _ _).trans (Nat.succ_le_succ size),?_,Or.inr ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl|m
      · exact ⟨P,ret,rfl⟩
      exact good _ m
    · push_cast
      linarith only [step.resolve_left h,S.progress ret A,large]

#print axioms select_anchor
#print axioms select
#print axioms progress
#print axioms iterate
end Slice
end Folk.Align
