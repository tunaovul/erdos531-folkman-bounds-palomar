module

public import Erdos531FolkmanBounds.Tower3.AlignBroad

/-! For the third call only the bound 1/L is required in (12).
Use all nonnegative multiples up to N in the first call. This permits
an error 4/N when summing unit steps. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m H B a q N L : ℕ}

/-- The horizontal list is represented by the full set of broad centres.
D will consist of two differences of elements of A, in original coordinates. -/
structure Certificate (A D : Set Vertex) (H R : ℕ) (ν : Law Tor) (C : ℤ → Law Tor) :
    Prop where
  diff : ∀ v ∈ A, ∀ w ∈ A, v-w ∈ D
  lift : ∀ h : ℕ, h ≤ H →
    (∀ α, broad ν H R α → ‖h • α‖ ≤ 1/100) → ∃ z, ((h:ℤ),z) ∈ D
  offset : ∀ v ∈ D, broad (C v.1) H R v.2
  defect : ∀ v ∈ D, ∀ w ∈ D, ∀ u ∈ D, v.1 + w.1 = u.1 →
    broad (C 0) H R (v.2 + w.2 - u.2)

structure Line (D : Set Vertex) (q N a : ℕ) : Prop where
  lift : ∀ i : ℕ, i ≤ N → ∃ z, (↑(q*i : ℕ),z) ∈ D
  zero : ∀ z : Tor, ((0:ℤ),z) ∈ D → ‖(q^a) • z‖ ≤ 2/(N:ℝ)^2
  defect : ∀ (i : ℕ) (x y z : Tor), (↑(q*i : ℕ),x) ∈ D → ((q:ℤ),y) ∈ D →
    (↑(q*(i+1) : ℕ),z) ∈ D → ‖(q^a) • (x+y-z)‖ ≤ 2/(N:ℝ)^2

theorem horizontal_small (hn : 200 ≤ N) {α : Tor}
    (h : ‖q • α‖ ≤ 2/(N:ℝ)^2) {i : ℕ} (hi : i ≤ N) :
    ‖(q*i) • α‖ ≤ 1/100 := by
  rw [mul_comm,mul_smul]
  have n : (200:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  apply norm_nsmul_le.trans
  apply (mul_le_mul (by exact_mod_cast hi : (i:ℝ) ≤ N) h (norm_nonneg _) (by positivity)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

namespace Line
variable {D : Set Vertex}

theorem sum_steps (line : Line D q N a) {β : Tor} (slope : ((q:ℤ),β) ∈ D)
    (i : ℕ) (hi : i ≤ N) (z : Tor) (hz : (↑(q*i : ℕ),z) ∈ D) :
    ‖(q^a) • z - i • ((q^a) • β)‖ ≤ (i+1 : ℝ)*(2/(N:ℝ)^2) := by
  induction i generalizing z with
  | zero =>
    simpa using line.zero z (by simpa using hz)
  | succ i ih =>
    obtain ⟨x,hx⟩ := line.lift i (by omega)
    have e : (q^a) • z - (i+1) • ((q^a) • β) =
        ((q^a) • x - i • ((q^a) • β)) - (q^a) • (x+β-z) := by
      rw [succ_nsmul,smul_sub,smul_add]
      abel
    rw [e]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (ih (by omega) x hx) (line.defect i x β z hx slope hz)).trans_eq
    push_cast
    ring

theorem error (line : Line D q N a) (hn : 0 < N)
    {β : Tor} (slope : ((q:ℤ),β) ∈ D)
    (i : ℕ) (hi : i ≤ N) (z : Tor) (hz : (↑(q*i : ℕ),z) ∈ D) :
    ‖(q^a) • z - i • ((q^a) • β)‖ ≤ 4/(N:ℝ) := by
  apply (line.sum_steps slope i hi z hz).trans
  have h : (i+1 : ℝ) ≤ 2*N := by exact_mod_cast (by omega : i+1 ≤ 2*N)
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2/(N:ℝ)^2)).trans
  exact le_of_eq (by field_simp; ring)

end Line

theorem step_error (h : Grid k m N B) (ha : a ≤ k) (hl : 8 ≤ h.T) :
    ((h.q^a:ℕ):ℝ)*(4/N) ≤ 1/(2*h.T) := by
  have ht := h.len
  have hn := ht.trans_le h.size
  have b : 8*(h.q^a*h.T) ≤ N := by
    apply le_trans _ h.upper
    have u : 8 ≤ h.q^k*h.T := hl.trans (Nat.le_mul_of_pos_left _ (pow_pos h.step _))
    apply (Nat.mul_le_mul u (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.step ha))).trans
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have c : 8*((↑(h.q^a:ℕ):ℝ)*h.T) ≤ N := by exact_mod_cast b
  linarith only [c]

theorem fourth_short (hl : 16 ≤ L) : 2*(2*L.sqrt.sqrt) ≤ L := by
  have ht : 4 ≤ L.sqrt := Nat.le_sqrt'.mpr hl
  have h := Nat.mul_le_mul_right L.sqrt ht
  have g := Nat.sqrt_le L
  have f := Nat.sqrt_le_self L.sqrt
  omega

/-- The increment in the second call has weight a+1. -/
theorem two_steps {D : Set Vertex} (line : Line D q N a) (h : Grid k m N B)
    (hk : 1 ≤ k) (ha : a ≤ k) (hl : 16 ≤ h.T)
    (slope : ∀ β : Tor, ((q:ℤ),β) ∈ D →
      ‖(h.q^(a+1)) • ((q^a) • β)‖ ≤ 1/(h.T:ℝ)^2)
    {j : ℕ} (hj : j ≤ 2*h.T.sqrt.sqrt)
    (z : Tor) (hz : (↑(q*h.q*j : ℕ),z) ∈ D) :
    ‖((q*h.q)^a) • z‖ ≤ 1/(h.T:ℝ) := by
  have hn := h.len.trans_le h.size
  have ht := h.len
  have small : 2*j ≤ h.T := (Nat.mul_le_mul_left _ hj).trans (fourth_short hl)
  have fit : h.q*j ≤ N := by
    apply le_trans _ h.width
    exact Nat.mul_le_mul ((pow_one h.q).symm.le.trans (Nat.pow_le_pow_right h.step hk)) (by omega)
  obtain ⟨β,hβ⟩ := line.lift 1 hn
  rw [mul_one] at hβ
  rw [mul_assoc q] at hz
  have err := line.error hn hβ (h.q*j) fit z hz
  have u := (norm_nsmul_le (n := h.q^a) (a := (q^a) • z - (h.q*j) • ((q^a) • β))).trans
    ((mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _)).trans (step_error h ha (by omega)))
  rw [smul_sub,← mul_smul,← mul_smul,← mul_pow,mul_comm h.q q,
    ← mul_assoc,← pow_succ,mul_comm (h.q^(a+1)),mul_smul] at u
  have v := (norm_nsmul_le (n := j) (a := (h.q^(a+1)) • ((q^a) • β))).trans
    (mul_le_mul_of_nonneg_left (slope β hβ) (Nat.cast_nonneg _))
  apply (norm_le_norm_sub_add _ (j • (h.q^(a+1) • (q^a • β)))).trans
  apply (add_le_add u v).trans
  have sm : 2*(j:ℝ) ≤ h.T := by exact_mod_cast small
  field_simp
  linarith

open Line
#print axioms horizontal_small
#print axioms sum_steps
#print axioms error
#print axioms step_error
#print axioms fourth_short
#print axioms two_steps
end Folk.Align
