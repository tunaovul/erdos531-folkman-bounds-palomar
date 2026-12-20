module

public import Erdos531FolkmanBounds.Tower3.AlignStmt

/-! Conditional third call. The sampled slice retains the parent before the affine
change of variables. The centre tested in the smaller call can be chosen after
the actual point and the third window are known. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align
namespace Frame
variable {m k J H D D' : ℕ} {ι : Type} {τ δ ε : ℝ} (e : Frame m)

def sampled (F : Test k (m+1)) (l : ℤ) : Test k m where
  a := F.a
  apos := F.apos
  budget := by have := F.budget; omega
  c := F.c * e.Q
  cpos := Nat.mul_pos F.cpos e.step
  shift := fun i => F.shift i.succ + (F.c : ℤ) * e.u i
  P t y := F.P (((e.Q^F.a : ℕ) : ℤ) * t)
    (join (F.shift 0 + (F.c : ℤ) * e.x l) y)
  real _ _ := F.real _ _
  base := by
    intro t y i
    simp only [← join_update_succ]
    exact F.base _ _ _
  axis y := (F.axis _).dilate _
  μ n := (F.μ (e.z l n)).push fun ξ => (e.Q^F.a) • ξ
  spec := by
    intro n
    have h := (F.spec (e.z l n)).dilate (e.Q^F.a)
    have eq : affine F.shift F.c (e.z l n) =
        join (F.shift 0 + (F.c : ℤ) * e.x l)
          (affine (fun i => F.shift i.succ + (F.c : ℤ) * e.u i) (F.c*e.Q) n) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [affine,z,y]; ring
    rw [eq] at h
    exact h

def batch (F : ι → Test k (m+1)) (r : Tup J) (p : ι × Fin J) :=
  e.sampled (F p.1) (r p.2)

variable {e} {F : ι → Test k (m+1)} {A : Pieces ι m}
  {r : Tup J} {i : ℤ} {n : Tup m} {g : Grid k m e.L D'}

/-- (14). One sample in the same piece gives a whole heavy ball for the
sampled test, with centre the dilated frequency of the target vertex. -/
theorem intercept (hr : ∀ t, r t ∈ box e.V) (hεδ : ε ≤ δ)
    (pre : e.Ready F A H τ δ i n) (hit : ¬e.Miss F A δ r i n)
    (ok : Good (e.batch F r) ε g n)
    (j : ι) (ξ : Tor) (hξ : heavy ((F j).μ (e.z i n)) H τ ξ) :
    ∃ θ : Tor, ‖θ - ξ‖ ≤ 1 / (H : ℝ) ∧
      ‖((e.Q*g.q) ^ (F j).a) • θ‖ ≤ 1 / (g.T : ℝ)^2 := by
  obtain ⟨B,hB,seen,θ,hθ,_,near⟩ := pre j ξ hξ
  obtain ⟨t,ht⟩ : ∃ t, e.see (F j) δ B (r t) n := by
    by_contra! h
    exact hit ⟨j,B,hB,seen,h⟩
  have mass : heavy ((e.batch F r (j,t)).μ n) e.L ε ((e.Q^(F j).a) • θ) := by
    unfold heavy
    dsimp only [batch,sampled]
    rw [Law.push_mass]
    exact (hεδ.trans ht).trans (Law.mass_mono _ (near _ (hr t)))
  refine ⟨θ,hθ,?_⟩
  rw [mul_comm e.Q, mul_pow, mul_smul]
  exact ok (j,t) _ mass

theorem aligned (room : e.Room k H D D' ε)
    (hr : ∀ t, r t ∈ box e.V) (hεδ : ε ≤ δ)
    (pre : e.Ready F A H τ δ i n) (hit : ¬e.Miss F A δ r i n)
    (ok : Good (e.batch F r) ε g n) (j : ι) (ξ : Tor)
    (hξ : heavy ((F j).μ (e.z i n)) H τ ξ) :
    ‖((e.Q*g.q) ^ (F j).a) • ξ‖ ≤ 1 / (g.T.sqrt : ℝ)^2 := by
  obtain ⟨θ,hθ,small⟩ := intercept hr hεδ pre hit ok j ξ hξ
  let q := e.Q*g.q
  have q1 : 1 ≤ q := Nat.mul_pos e.step g.step
  have a : (F j).a ≤ k := by have := (F j).budget; omega
  apply le_trans _ (room.radius g)
  calc
    _ ≤ ‖(q ^ (F j).a) • θ‖ + ‖(q ^ (F j).a) • θ - (q ^ (F j).a) • ξ‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le ((q ^ (F j).a) • θ) ((q ^ (F j).a) • θ - (q ^ (F j).a) • ξ)
    _ ≤ _ := by
      apply add_le_add small
      rw [← smul_sub]
      apply norm_nsmul_le.trans
      rw [Nat.cast_pow, ← mul_one_div]
      exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast q1) a) hθ
        (norm_nonneg _) (by positivity)

#print axioms intercept
#print axioms aligned
end Frame
end Folk.Align
