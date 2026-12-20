module

public import Erdos531FolkmanBounds.Tower4.Positive

/-! REPORT7 §3.1 line 119. Choose the anchor by penalizing bad pairs. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

variable {α : Type}
theorem Law.ev_congr (μ : Law α) {f g : α → ℝ} (e : ∀ x ∈ μ.supp, f x = g x) :
    μ.ev f = μ.ev g := sum_congr rfl fun x hx => congrArg (μ.wt x * ·) (e x hx)
theorem Law.mass_eq (μ : Law α) (p : α → Prop) : μ.mass p = ∑ x ∈ μ.supp with p x, μ.wt x :=
  (sum_filter _ _).symm
theorem Law.ev_one (μ : Law α) : μ.ev (fun _ => 1) = μ.mass (fun _ => True) := by
  simp [Law.ev,Law.mass]

def star (W : Plane) {N : ℕ} (hn : 0 < N) (m : Law Vertex) (v : Vertex) : Law Vertex where
  supp := m.supp
  wt z := m.wt z * W.B N (z-v)
  nn z hz := mul_nonneg (m.nn z hz) (W.B_nn _ _)
  total := m.sum_le zero_le_one (fun _ _ => W.B_le hn _)

theorem star_ev (W : Plane) {N : ℕ} (hn : 0 < N) (m : Law Vertex) (v : Vertex)
    (f : Vertex → ℝ) :
    (star W hn m v).ev f = m.ev fun z => W.B N (z-v) * f z := by
  simp [Law.ev,star,mul_assoc]
theorem star_mass (W : Plane) {N : ℕ} (hn : 0 < N) (m : Law Vertex)
    (p : Vertex → Prop) (v : Vertex) :
    (star W hn m v).mass p = (m.cut p).ev fun z => W.B N (z-v) := by
  rw [Law.cut_ev]
  simp [Law.mass,Law.ev,star,mul_ite]

def common (B : Vertex → ℝ) (m : Law Vertex) (z w : Vertex) :=
  m.ev fun v => B (z-v) * B (w-v)
def bad (B : Vertex → ℝ) (m : Law Vertex) (r : ℝ) (z w : Vertex) :=
  common B m z w < r^400
def degree (B : Vertex → ℝ) (m : Law Vertex) (r : ℝ) (S : Law Vertex) (z : Vertex) :=
  S.mass (bad B m r z)

theorem bad_average (W : Plane) {N : ℕ} (hn : 0 < N) (m : Law Vertex) (r : ℝ) :
    m.ev (fun v => (star W hn m v).ev (degree (W.B N) m r (star W hn m v))) ≤ r^400 := by
  let B := W.B N
  let I (z w : Vertex) : ℝ := if bad B m r z w then 1 else 0
  have e (v : Vertex) : (star W hn m v).ev (degree B m r (star W hn m v)) =
      m.ev fun z => m.ev fun w => B (z-v)*B (w-v)*I z w := by
    rw [star_ev]
    apply Law.ev_congr
    intro z _
    unfold degree
    rw [← Law.ev_ind,star_ev,← Law.ev_mul]
    apply Law.ev_congr
    intro w _
    unfold I B
    rw [mul_assoc]
  have nn : 0 ≤ r^400 := by positivity
  change m.ev (fun v => (star W hn m v).ev (degree B m r (star W hn m v))) ≤ _
  simp_rw [e]
  rw [Law.ev_comm]
  apply m.sum_le nn
  intro z _
  rw [Law.ev_comm]
  apply m.sum_le nn
  intro w _
  rw [Law.ev_right]
  unfold I
  split
  · next h => rw [mul_one]; exact (show common B m z w < r^400 from h).le
  rwa [mul_zero]

theorem anchor_exists {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r)
    (hn : 0 < N) (hl : 0 < shrink N r 1000) :
    let m := graph W hl
    ∃ v, (r^2 ≤ (star W hn m v).mass (high r N)) ∧
      (star W hn m v).ev (degree (W.B N) m r (star W hn m v)) ≤ r^300 := by
  intro m
  let A (v) := (star W hn m v).mass (high r N)
  let D (v) := (star W hn m v).ev (degree (W.B N) m r (star W hn m v))
  have hr := t.pos
  have highAv : 4*r^2 ≤ m.ev A := by
    unfold A
    simp_rw [star_mass]
    exact high_pairs t hn hl
  have badAv : m.ev D ≤ r^400 := bad_average W hn m r
  have dp (v) : 0 ≤ D v := Law.ev_nn _ (fun _ _ => Law.mass_nn _ _)
  have ex : ∃ v ∈ m.supp, r^2 < A v - (r^300)⁻¹ * D v := by
    by_contra! h
    have u : m.ev (fun v => A v - (r^300)⁻¹ * D v) ≤ r^2 := m.sum_le (sq_nonneg r) h
    rw [Law.ev_sub,Law.ev_mul] at u
    have b := mul_le_mul_of_nonneg_left badAv (by positivity : 0 ≤ (r^300)⁻¹)
    rw [show r^400 = r^300*r^100 by rw [← pow_add],inv_mul_cancel_left₀ (by positivity)] at b
    linarith [pow_gap hr t.small (show 2 < 100 by decide),sq_pos_of_pos hr]
  obtain ⟨v,_,h⟩ := ex
  refine ⟨v,?_,?_⟩
  · change r^2 ≤ A v
    linarith [mul_nonneg (by positivity : 0 ≤ (r^300)⁻¹) (dp v)]
  have av : A v ≤ 1 := Law.mass_le_one _ _
  have lt : (r^300)⁻¹ * D v ≤ 1 := by linarith [sq_nonneg r]
  rwa [inv_mul_le_iff₀ (by positivity),mul_one] at lt
#print axioms anchor_exists
end Folk
