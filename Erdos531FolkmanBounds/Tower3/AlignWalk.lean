module

public import Erdos531FolkmanBounds.Tower3.AlignNoise

/-! From a kernel bound to the probability of a rounded four-edge difference. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H R : ℕ} {A M Q : Law Vertex} {C e : ℝ}

theorem flag_mass {α : Type} (M : Law α) (p : α → Prop) :
    M.ev (fun v => flag (p v)) = M.mass p := M.ev_ind p

theorem blur_lower (W : Plane) (hh : 0 < H) (R : ℕ) (v : Vertex) (hv : v.1 ∈ box (2*H)) :
    (W.μ v.1).ev (fun a => chance H R a v.2) ≤
      8*H * atom (blurred (graph W (Nat.mul_pos (by decide : 0 < 4) hh)) H R) v := by
  have lim : |(v.1:ℝ)| ≤ 2*H := by rw [abs_le]; rw [box,mem_Icc] at hv; exact_mod_cast hv
  have mem : v.1 ∈ box (4*H) := by rw [box,mem_Icc] at hv ⊢; omega
  have w : 1 ≤ 8*H*D (4*H) v.1 := by
    rw [D_inside mem,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg H)]
  rw [atom,← flag_mass,blurred_ev,graph_ev]
  let f (i : ℤ) := (W.μ i).ev (fun a => (noise R).ev fun j => flag (perturb H (i,a) j = v))
  have nn (i) : 0 ≤ f i := Law.ev_nn _ fun _ _ =>
    Law.ev_nn _ fun _ _ => by unfold flag; split <;> simp
  have t : D (4*H) v.1*f v.1 ≤ av (4*H) f :=
    single_le_sum (fun i _ => mul_nonneg (D_nn (4*H) i) (nn i)) mem
  have eq : (W.μ v.1).ev (fun a => chance H R a v.2) = f v.1 := by
    apply Law.ev_congr
    intro a _
    rw [chance,← flag_mass]
    apply Law.ev_congr
    intro j _
    simp [perturb,Prod.ext_iff]
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 8*(H:ℝ)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (nn _) w

def edgeLaw (W : Plane) (hh : 0 < H) (R : ℕ) :=
  blurred (graph W (Nat.mul_pos (by decide : 0 < 4) hh)) H R

theorem edge_bound (W : Plane) (hh : 0 < H) (hr : 12 ≤ R)
    (v w : Vertex) (hv : v.1 ∈ box H) (hw : w.1 ∈ box H) :
    W.B H (v-w) ≤ 144*H * atom (edgeLaw W hh R) (snap H v - snap H w) + tol R := by
  have t := (W.μ (v.1-w.1)).ev_loss (by unfold tol; positivity : 0 ≤ tol R)
    (fun a => kernel_noise hh hr a v.2 w.2)
  rw [Law.ev_mul] at t
  rw [Plane.B_eq]
  apply t.trans
  apply add_le_add_left
  have m : (snap H v - snap H w).1 ∈ box (2*H) := by
    simp only [snap,Prod.fst_sub,box,mem_Icc] at hv hw ⊢
    omega
  apply (mul_le_mul_of_nonneg_left (blur_lower W hh R _ m) (by norm_num : (0:ℝ) ≤ 18)).trans
  unfold edgeLaw
  exact le_of_eq (by ring)

theorem bounded_product {x y a b : ℝ}
    (ex : x ≤ a + e) (ey : y ≤ b + e) (hy : 0 ≤ y)
    (ux : x ≤ 1) (uy : y ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    x*y ≤ a*b + 2*e := by
  rcases le_total a 1 with h|h
  · linarith only [mul_le_mul_of_nonneg_right ex hy,mul_le_mul_of_nonneg_left ey ha,
      mul_le_mul_of_nonneg_left uy he,mul_le_mul_of_nonneg_right h he]
  linarith only [mul_le_of_le_one_left hy ux,ey,le_mul_of_one_le_left hb h,he]

theorem correlate (hh : 0 < H) (rowBound : ∀ x, row M x ≤ 1/H)
    (hc : 0 ≤ C) (he : 0 ≤ e) (a b : Vertex)
    (f g : Vertex → ℝ)
    (hf : ∀ z ∈ M.supp, 0 ≤ f z ∧ f z ≤ 1 ∧
      f z ≤ C*H*atom Q (snap H a - snap H z) + e)
    (hg : ∀ z ∈ M.supp, 0 ≤ g z ∧ g z ≤ 1 ∧
      g z ≤ C*H*atom Q (snap H b - snap H z) + e) :
    M.ev (fun z => f z*g z) ≤ C^2 * H *
      atom (differences Q) (snap H a - snap H b) + 2*e := by
  have t (z) (hz : z ∈ M.supp) :
      f z*g z ≤ (C*H)^2 * (atom Q (snap H a - snap H z) * atom Q (snap H b - snap H z)) + 2*e := by
    rw [sq,mul_mul_mul_comm (C*H)]
    obtain ⟨u,v,w⟩ := hf z hz
    obtain ⟨i,j,k⟩ := hg z hz
    exact bounded_product w k i v j (mul_nonneg (by positivity) (atom_nn _ _))
      (mul_nonneg (by positivity) (atom_nn _ _)) he
  have s := M.ev_mono t
  rw [Law.ev_add,Law.ev_mul] at s
  apply s.trans
  apply add_le_add _ (M.ev_const (by positivity))
  apply (mul_le_mul_of_nonneg_left (cross M Q H a b rowBound) (sq_nonneg (C*H))).trans_eq
  field_simp


def four (W : Plane) (hh : 0 < H) (R : ℕ) :=
  differences (differences (edgeLaw W hh R))

theorem walks (W : Plane) (hh : 0 < H) (hr : 12 ≤ R) (rowBound : ∀ x, row M x ≤ 1/H)
    (boxed : ∀ z ∈ M.supp, z.1 ∈ box H) (v w : Vertex) (hv : v ∈ M.supp) (hw : w ∈ M.supp) :
    paths (W.B H) M v w ≤ ((144:ℝ)^2)^2 * H *
      atom (four W hh R) (snap H v - snap H w) + 2*(2*tol R) := by
  have pos : 0 ≤ tol R := by unfold tol; positivity
  have one (x : Vertex) (hx : x ∈ M.supp) (y : Vertex) (hy : y ∈ M.supp) :
      0 ≤ W.B H (x-y) ∧ W.B H (x-y) ≤ 1 ∧ W.B H (x-y) ≤
        144*H * atom (edgeLaw W hh R) (snap H x - snap H y) + tol R :=
    ⟨W.B_nn _ _,W.B_le hh _,edge_bound W hh hr x y (boxed x hx) (boxed y hy)⟩
  have two (x : Vertex) (hx : x ∈ M.supp) (y : Vertex) (hy : y ∈ M.supp) :
      0 ≤ common (W.B H) M x y ∧ common (W.B H) M x y ≤ 1 ∧
      common (W.B H) M x y ≤ 144^2 * H *
        atom (differences (edgeLaw W hh R)) (snap H x - snap H y) + 2*tol R := by
    refine ⟨common_nn _ _ _ _ _,?_,correlate hh rowBound (by norm_num) pos x y
      (fun z => W.B H (x-z)) (fun z => W.B H (y-z)) (one x hx) (one y hy)⟩
    exact M.sum_le zero_le_one fun z _ =>
      (mul_le_of_le_one_right (W.B_nn _ _) (W.B_le hh _)).trans (W.B_le hh _)
  exact correlate hh rowBound (by norm_num) (by positivity) v w
    (common (W.B H) M v) (common (W.B H) M w) (two v hv) (two w hw)

#print axioms flag_mass
#print axioms blur_lower
#print axioms edge_bound
#print axioms bounded_product
#print axioms correlate
#print axioms walks
end Folk.Align
