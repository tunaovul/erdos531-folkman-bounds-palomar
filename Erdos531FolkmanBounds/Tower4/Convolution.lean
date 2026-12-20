module

public import Erdos531FolkmanBounds.Tower4.Edges

/-! REPORT7 §3.1 line 121. Two-step and four-step counting convolutions. -/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise
namespace Folk

def walks2 (H : Finset Vertex) (F : Vertex → ℝ) (a b : Vertex) :=
  ∑ x ∈ H, F (a-x) * F (x-b)
def walks4 (H : Finset Vertex) (F : Vertex → ℝ) (a b : Vertex) :=
  ∑ v ∈ H, walks2 H F a v * walks2 H F v b

theorem walks2_nn (H : Finset Vertex) {F : Vertex → ℝ} (nn : ∀ z, 0 ≤ F z)
    (a b : Vertex) : 0 ≤ walks2 H F a b :=
  sum_nonneg fun _ _ => mul_nonneg (nn _) (nn _)

theorem common_symm (B : Vertex → ℝ) (m : Law Vertex) (a b : Vertex) :
    common B m a b = common B m b a := m.ev_congr fun _ _ => mul_comm _ _

theorem common_bound (W : Plane) {N L : ℕ} (hn : 0 < N) (hl : 0 < L) (a b : Vertex) :
    (L:ℝ)*common (W.B N) (graph W hl) a b ≤
      walks2 (nodes W N L) (edge W N) (snap N a) (snap N b) := by
  apply le_trans _ (snap_sum W N hl
    (fun x => edge W N (snap N a-x)*edge W N (x-snap N b))
    (fun _ => mul_nonneg (edge_nn _ _ _) (edge_nn _ _ _)))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Law.ev_mono
  intro z _
  rw [B_symm W hn b z]
  exact mul_le_mul (edge_le W hn a z) (edge_le W hn z b) (W.B_nn _ _) (edge_nn _ _ _)

theorem paths_bound (W : Plane) {N L : ℕ} (hn : 0 < N) (hl : 0 < L) (a b : Vertex) :
    (L:ℝ)^3 * paths (W.B N) (graph W hl) a b ≤
      walks4 (nodes W N L) (edge W N) (snap N a) (snap N b) := by
  let H := nodes W N L
  let E := edge W N
  have nn := walks2_nn H (edge_nn W N)
  apply le_trans _ (snap_sum W N hl
    (fun v => walks2 H E (snap N a) v * walks2 H E v (snap N b))
    (fun _ => mul_nonneg (nn _ _) (nn _ _)))
  rw [show (L:ℝ)^3 = L*((L:ℝ)^2) by ring,mul_assoc,paths,← Law.ev_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Law.ev_mono
  intro u _
  rw [common_symm _ _ b u,sq,mul_mul_mul_comm]
  exact mul_le_mul (common_bound W hn hl a u) (common_bound W hn hl u b)
    (mul_nonneg (Nat.cast_nonneg _) (common_nn _ _ _ _ _)) (nn _ _)

abbrev Quad := Vertex × Vertex × Vertex × Vertex
def route (a b : Vertex → Vertex) (p : Quad) : Quad :=
  (a p.1 - p.2.2.1, p.2.2.1 - p.2.1, p.2.1 - p.2.2.2, p.2.2.2 - b p.1)
def routeWt (F : Vertex → ℝ) (q : Quad) :=
  F q.1 * F q.2.1 * (F q.2.2.1 * F q.2.2.2)

theorem route_sum (a b : Vertex → Vertex) (p : Quad) :
    (route a b p).1 + (route a b p).2.1 + (route a b p).2.2.1 + (route a b p).2.2.2 =
      a p.1 - b p.1 := by simp [route]

theorem walks4_sum (H D : Finset Vertex) (a b : Vertex → Vertex)
    (cond : ∀ d ∈ D, a d ∈ H ∧ b d ∈ H ∧ a d - b d = d)
    (F : Vertex → ℝ) (nn : ∀ z, 0 ≤ F z) :
    ∑ d ∈ D, walks4 H F (a d) (b d) ≤ (∑ z ∈ H-H, F z)^4 := by
  let S := D ×ˢ H ×ˢ H ×ˢ H
  let T := H-H
  have inject : Set.InjOn (route a b) (S : Set Quad) := by
    intro p hp q hq e
    have dp := (cond _ (mem_product.mp hp).1).2.2
    have dq := (cond _ (mem_product.mp hq).1).2.2
    have id : p.1 = q.1 := by rw [← dp,← dq,← route_sum,← route_sum,e]
    simp only [route,Prod.mk.injEq,id,sub_right_inj] at e
    obtain ⟨u,v,w,_⟩ := e
    rw [u,sub_right_inj] at v
    rw [v,sub_right_inj] at w
    exact Prod.ext id (Prod.ext v (Prod.ext u w))
  have sub : S.image (route a b) ⊆ T ×ˢ T ×ˢ T ×ˢ T := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    simp only [S,mem_product] at hp
    obtain ⟨d,x,i,j⟩ := hp
    obtain ⟨u,v,_⟩ := cond _ d
    simp only [route,mem_product]
    exact ⟨sub_mem_sub u i,sub_mem_sub i x,sub_mem_sub x j,sub_mem_sub j v⟩
  calc
    _ = ∑ p ∈ S.image (route a b), routeWt F p := by
      rw [sum_image inject]
      simp only [walks4,walks2,S,sum_product,routeWt,route]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro x _
      rw [sum_mul]
      exact sum_congr rfl fun y _ => mul_sum _ _ _
    _ ≤ ∑ p ∈ T ×ˢ T ×ˢ T ×ˢ T, routeWt F p :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
        mul_nonneg (mul_nonneg (nn _) (nn _)) (mul_nonneg (nn _) (nn _))
    _ = _ := by
      simp only [routeWt,sum_product,mul_assoc,← mul_sum,← sum_mul]
      unfold T
      ring

theorem difference_bound (W : Plane) {N L : ℕ} (hn : 0 < N) (hl : 0 < L)
    {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30) {P : Law Vertex} (rich : Rich W N L r hl P) :
    let A := P.supp.image (snap N)
    ((A-A).card : ℝ) ≤ r⁻¹^810*L := by
  intro A
  let H := nodes W N L
  have sub : A ⊆ H := image_mono (snap N) rich.2.1
  have ex (d : Vertex) : ∃ a b, d ∈ A-A → a ∈ A ∧ b ∈ A ∧ a-b = d := by
    by_cases h : d ∈ A-A
    · obtain ⟨a,u,b,v,e⟩ := mem_sub.mp h
      exact ⟨a,b,fun _ => ⟨u,v,e⟩⟩
    exact ⟨0,0,fun g => (h g).elim⟩
  choose a b hab using ex
  have lower (d) (hd : d ∈ A-A) : (L:ℝ)^3*r^804 ≤ walks4 H (edge W N) (a d) (b d) := by
    obtain ⟨u,v,_⟩ := hab d hd
    obtain ⟨x,hx,ex⟩ := mem_image.mp u
    obtain ⟨y,hy,ey⟩ := mem_image.mp v
    rw [← ex,← ey]
    exact (mul_le_mul_of_nonneg_left (rich.2.2.2 _ hx _ hy) (by positivity)).trans
      (paths_bound W hn hl x y)
  have upper := walks4_sum H (A-A) a b (fun d hd =>
      ⟨sub (hab d hd).1,sub (hab d hd).2.1,(hab d hd).2.2⟩) _ (edge_nn W N)
  have bnd := (sum_le_sum lower).trans (upper.trans (pow_le_pow_left₀
    (sum_nonneg (fun z _ => edge_nn W N z)) (edge_total W N hl) 4))
  rw [sum_const,nsmul_eq_mul] at bnd
  have l : (0:ℝ) < L := by exact_mod_cast hl
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ)^3*r^804)
  apply bnd.trans
  have small : 100000000*r^6 ≤ 1 := by
    have u := pow_le_pow_of_le_one hr.le (show r ≤ 1 by linarith) (show 1 ≤ 6 by decide)
    rw [pow_one] at u
    linarith
  rw [inv_pow,show r^810 = r^804*r^6 by rw [← pow_add]]
  field_simp
  linarith
#print axioms difference_bound
end Folk
