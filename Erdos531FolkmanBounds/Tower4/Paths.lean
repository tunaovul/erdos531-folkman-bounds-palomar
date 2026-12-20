module

public import Erdos531FolkmanBounds.Tower4.Anchor

/-! REPORT7 §3.1 line 119. Deletion and paths of length four. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

def paths (B : Vertex → ℝ) (m : Law Vertex) (z w : Vertex) :=
  m.ev fun u => common B m z u * common B m w u

theorem common_nn (W : Plane) (N : ℕ) (m : Law Vertex) (z w : Vertex) :
    0 ≤ common (W.B N) m z w :=
  m.ev_nn fun _ _ => mul_nonneg (W.B_nn _ _) (W.B_nn _ _)

theorem paths_lower {W : Plane} {N : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (m : Law Vertex) (v : Vertex)
    (large : r^2 ≤ total (star W hn m v)) {z w : Vertex}
    (hz : degree (W.B N) m r (star W hn m v) z ≤ r^140)
    (hw : degree (W.B N) m r (star W hn m v) w ≤ r^140) :
    r^804 ≤ paths (W.B N) m z w := by
  let S := star W hn m v
  let B := W.B N
  let f (u) := common B m z u * common B m w u
  have pos (u) : 0 ≤ f u := mul_nonneg (common_nn _ _ _ _ _) (common_nn _ _ _ _ _)
  have t : S.ev (fun u => r^800 * (1 - (if bad B m r z u then 1 else 0) -
      (if bad B m r w u then 1 else 0))) ≤ S.ev f := by
    apply Law.ev_mono
    intro u _
    by_cases g : bad B m r z u
    · rw [ite_eq_left g]
      split <;> simp <;> linarith [pos u,pow_pos hr 800]
    rw [ite_eq_right g]
    by_cases h : bad B m r w u
    · rw [ite_eq_left h]; simpa using pos u
    rw [ite_eq_right h,sub_zero,sub_zero,mul_one,show r^800 = r^400*r^400 by rw [← pow_add]]
    exact mul_le_mul (le_of_not_gt g) (le_of_not_gt h) (by positivity) (common_nn _ _ _ _ _)
  rw [Law.ev_mul,Law.ev_sub,Law.ev_sub,Law.ev_one,Law.ev_ind,Law.ev_ind] at t
  have b : r^4 ≤ S.mass (fun _ => True) - S.mass (bad B m r z) - S.mass (bad B m r w) := by
    unfold degree at hz hw
    unfold total at large
    unfold S B
    linarith [pow_gap hr sm (show 2 < 4 by decide),pow_gap hr sm (show 2 < 140 by decide),
      sq_nonneg r]
  rw [show r^804 = r^800*r^4 by rw [← pow_add]]
  apply ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ r^800)).trans t).trans
  unfold S
  rw [star_ev]
  exact m.ev_mono fun u _ => mul_le_of_le_one_left (pos u) (W.B_le hn _)

theorem trim_cost {S : Law Vertex} {r : ℝ} (hr : 0 < r)
    {d : Vertex → ℝ} (pos : ∀ z, 0 ≤ d z) (small : S.ev d ≤ r^300) :
    ∀ p : Vertex → Prop, S.mass p ≤ (S.cut (fun z => d z ≤ r^140)).mass p + r^160 := by
  intro p
  rw [← Law.ev_ind,← Law.ev_ind,Law.cut_ev]
  apply le_of_mul_le_mul_left _ (show 0 < r^140 by positivity)
  rw [mul_add,← pow_add,← Law.ev_mul,← Law.ev_mul]
  apply le_trans _ (add_le_add le_rfl small)
  rw [← Law.ev_add]
  apply Law.ev_mono
  intro z _
  by_cases h : d z ≤ r^140
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (pos z)
  rw [ite_eq_right h,mul_zero,zero_add]
  split <;> linarith [pos z]

def Rich (W : Plane) (N L : ℕ) (r : ℝ) (hl : 0 < L) (P : Law Vertex) : Prop :=
  r^2/2 ≤ total P ∧ P.supp ⊆ (graph W hl).supp ∧
  (∀ z ∈ P.supp, P.wt z ≤ (graph W hl).wt z) ∧
  ∀ z ∈ P.supp, ∀ w ∈ P.supp, r^804 ≤ paths (W.B N) (graph W hl) z w

def CoverGoal : Prop :=
  ∀ (W : Plane) (N : ℕ) (r : ℝ), Tests W N r →
    ∀ (hl : 0 < shrink N r 1000) (P : Law Vertex), Rich W N _ r hl P →
    ∀ m ∈ ({3,4,6} : Finset ℕ), ∃ A : Finset Tor, (A.card:ℝ) ≤ r⁻¹^6600 ∧
    ∀ z : Fin m → Vertex, (∀ i, z i ∈ P.supp) → (signedSum z).1 = 0 →
      ∃ a ∈ A, ‖(signedSum z).2 - a‖ ≤ 6 / (N:ℝ)

theorem restrict_of_cover (cover : CoverGoal) : RestrictGraph := by
  intro W N r t
  have hr := t.pos
  obtain ⟨hl,_,fit,_⟩ := scale_bounds hr t.small (show 0 < 1000 by decide)
    (show 1000 < 10^8 by decide) t.large
  have hn : 0 < N := by omega
  let m := graph W hl
  obtain ⟨v,hv,badPairs⟩ := anchor_exists t hn hl
  let S := star W hn m v
  let d := degree (W.B N) m r S
  let P := S.cut fun z => d z ≤ r^140
  have cost (p) : S.mass p ≤ P.mass p + r^160 :=
    trim_cost hr (d := d) (fun _ => S.mass_nn _) badPairs p
  have highP : r^2/2 ≤ P.mass (high r N) := by
    have hh : r^2 ≤ S.mass (high r N) := hv
    linarith [cost (high r N),pow_gap hr t.small (show 2 < 160 by decide),sq_nonneg r]
  refine ⟨P,highP,⟨v,?_,?_⟩,cover W N r t hl P ?_⟩
  · intro p
    apply le_trans (b := S.mass p)
    · rw [← Law.ev_ind,← Law.ev_ind]
      exact S.cut_le _ (fun z => by split <;> norm_num)
    rw [show S = star W hn m v from rfl,star_mass,Law.cut_ev]
    unfold m
    rw [graph_ev]
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    simp [Law.ev,mul_ite]
  · apply le_trans _ (cost (fun _ => True))
    rw [show S = star W hn m v from rfl,star_mass,Law.cut_ev]
    unfold m
    rw [graph_ev]
    simp [Law.ev]
  · have ss : P.supp ⊆ m.supp := filter_subset _ _
    refine ⟨highP.trans (P.mass_mono fun _ _ => trivial),ss,?_,?_⟩
    · intro z hz
      exact mul_le_of_le_one_right (m.nn _ (ss hz)) (W.B_le hn _)
    intro z hz w hw
    have big : r^2 ≤ total S := hv.trans (S.mass_mono fun _ _ => trivial)
    exact paths_lower hr t.small hn m v big (mem_filter.mp hz).2 (mem_filter.mp hw).2
#print axioms restrict_of_cover
end Folk
