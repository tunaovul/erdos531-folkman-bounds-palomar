module

public import Erdos531FolkmanBounds.Tower4.Round

/-! REPORT7 §3.1 line 121. Weighted edges on the rounded graph. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Folk

def edge (W : Plane) (N : ℕ) (z : Vertex) :=
  (W.μ z.1).ev (fun a => gridWeight N (rounded N a - z.2))
def nodes (W : Plane) (N L : ℕ) := (graphSet W L).image (snap N)

theorem edge_nn (W : Plane) (N : ℕ) (z : Vertex) : 0 ≤ edge W N z :=
  Law.ev_nn _ fun _ _ => gridWeight_nn _ _

theorem edge_le (W : Plane) {N : ℕ} (hn : 0 < N) (z w : Vertex) :
    W.B N (z-w) ≤ edge W N (snap N z - snap N w) := by
  rw [Plane.B_eq]
  exact (W.μ (z.1-w.1)).ev_mono fun a _ => round_majorant hn a z.2 w.2

theorem edge_row (W : Plane) (N : ℕ) (x : ℤ) (T : Finset Tor) :
    ∑ y ∈ T, edge W N (x,y) ≤ 18 := by
  simp only [edge,Law.ev]
  rw [sum_comm]
  simp only [← mul_sum]
  apply Law.sum_le _ (by norm_num)
  intro a _
  have inj : Function.Injective (fun y => rounded N a - y) := by
    intro y z e
    exact sub_right_inj.mp e
  rw [← sum_image inj.injOn]
  exact gridWeight_le _ _

theorem node_fst {W : Plane} {N L : ℕ} {z : Vertex} (m : z ∈ nodes W N L) :
    z.1 ∈ box L := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp m
  exact (graph_mem.mp hz).1

theorem edge_total (W : Plane) (N : ℕ) {L : ℕ} (hl : 0 < L) :
    ∑ z ∈ nodes W N L - nodes W N L, edge W N z ≤ 100*L := by
  let T := nodes W N L - nodes W N L
  have sub : T ⊆ box (2*L) ×ˢ T.image Prod.snd := by
    intro z hz
    refine mem_product.mpr ⟨?_,mem_image_of_mem _ hz⟩
    obtain ⟨a,ma,b,mb,rfl⟩ := mem_sub.mp hz
    have x := node_fst ma
    have y := node_fst mb
    simp only [box,mem_Icc,Prod.fst_sub] at x y ⊢
    omega
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => edge_nn W N i)).trans
  rw [sum_product]
  apply (sum_le_sum (fun x _ => edge_row W N x (T.image Prod.snd))).trans
  rw [sum_const,nsmul_eq_mul,box_card]
  push_cast
  linarith [show (1:ℝ) ≤ L by exact_mod_cast hl]

theorem graph_row (W : Plane) {L : ℕ} (hl : 0 < L) (x : ℤ) :
    row (graph W hl) x ≤ 1/L := by
  rw [row,← Law.ev_ind,graph_ev]
  rw [av,sum_eq_single x]
  · simp only [smul_eq_mul,ite_true]
    exact (mul_le_of_le_one_right (D_nn _ _) ((W.μ x).ev_const zero_le_one)).trans (D_le hl x)
  · intro j _ h
    simp [h,Law.ev]
  intro h
  rw [box,mem_Icc] at h
  have k : (L:ℝ) ≤ |(x:ℝ)| := by
    have t : (L:ℤ) ≤ |x| := by
      rcases le_total 0 x with e|e
      · rw [abs_of_nonneg e]; omega
      rw [abs_of_nonpos e]; omega
    exact_mod_cast t
  simp [D,max_eq_left (sub_nonpos.mpr k)]

theorem snap_sum (W : Plane) (N : ℕ) {L : ℕ} (hl : 0 < L)
    (f : Vertex → ℝ) (nn : ∀ z, 0 ≤ f z) :
    (L:ℝ) * (graph W hl).ev (fun z => f (snap N z)) ≤ ∑ a ∈ nodes W N L, f a := by
  let m := graph W hl
  have p : (0:ℝ) < L := by exact_mod_cast hl
  have maps : ∀ z ∈ m.supp, snap N z ∈ nodes W N L := fun _ h => mem_image_of_mem _ h
  rw [Law.ev,← sum_fiberwise_of_maps_to maps,mul_sum]
  apply sum_le_sum
  intro a _
  have b : (∑ z ∈ m.supp with snap N z = a, m.wt z) ≤ 1/L := by
    apply le_trans _ (graph_row W hl a.1)
    rw [sum_filter,row,Law.mass]
    apply sum_le_sum
    intro z hz
    split
    · next e =>
        have u := congrArg Prod.fst e
        have v : z.1 = a.1 := u
        simp [v,m]
    split
    · exact m.nn z hz
    exact le_rfl
  have e : (∑ z ∈ m.supp with snap N z = a, m.wt z * f (snap N z)) =
      (∑ z ∈ m.supp with snap N z = a, m.wt z) * f a := by
    rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  change (L:ℝ)*(∑ z ∈ m.supp with snap N z = a, m.wt z * f (snap N z)) ≤ _
  rw [e,← mul_assoc]
  exact mul_le_of_le_one_left (nn _) (by rwa [mul_comm,← le_div_iff₀ p])
#print axioms snap_sum
#print axioms edge_total
end Folk
