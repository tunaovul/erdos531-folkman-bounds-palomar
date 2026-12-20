module

public import Erdos531FolkmanBounds.Tower4.Stmt
public import Mathlib.Tactic.Abel

/-! REPORT7 §3.3, lines 171–172. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

theorem shortLift (x : Tor) : ∃ t : ℝ, (t : Tor) = x ∧ |t| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | _ t =>
    change ∃ s : ℝ, (s : Tor) = (t : Tor) ∧ |s| = ‖(t : Tor)‖
    refine ⟨t - round t, ?_, (UnitAddCircle.norm_eq).symm⟩
    have h : ((↑(round t) : ℝ) : Tor) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨round t, by simp [zsmul_eq_mul]⟩
    rw [AddCircle.coe_sub, h, sub_zero]

theorem lift_unique {s t : ℝ} (h : (s : Tor) = (t : Tor)) (h' : |s - t| < 1) :
    s = t := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1 (x := s-t)).mp
    (by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_eq_mul, mul_one] at hn
  rw [← hn] at h'
  have hi : |n| < (1 : ℤ) := by exact_mod_cast h'
  have : n = 0 := by have := abs_lt.mp hi; omega
  rw [this, Int.cast_zero] at hn
  linarith

/-- Uniform stability for a finite abelian group. -/
theorem cyclicStability {G : Type} [AddCommGroup G] [Fintype G] (g : G → Tor)
    {δ : ℝ} (small : 4*δ < 1) (approx : ∀ i j, ‖g i + g j - g (i+j)‖ ≤ δ) :
    ∃ f : G →+ Tor, ∀ i, ‖g i - f i‖ ≤ δ := by
  choose d hd nd using fun i j => shortLift (g i + g j - g (i+j))
  have bound (i j) : |d i j| ≤ δ := (nd i j).trans_le (approx i j)
  have cocycle (i j k : G) : d i j + d (i+j) k = d i (j+k) + d j k := by
    apply lift_unique
    · simp only [AddCircle.coe_add, hd, add_assoc i j k]
      abel
    · have h₁ := abs_le.mp (bound i j)
      have h₂ := abs_le.mp (bound (i+j) k)
      have h₃ := abs_le.mp (bound i (j+k))
      have h₄ := abs_le.mp (bound j k)
      exact abs_lt.mpr (by constructor <;> linarith)
  let b (i : G) := (∑ j, d i j) / Fintype.card G
  have pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have eqn (i j : G) : d i j + b (i+j) = b i + b j := by
    have s := sum_congr (s₁ := (univ : Finset G)) rfl fun k _ => cocycle i j k
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
        show (∑ k, d i (j+k)) = ∑ k, d i k from Equiv.sum_comp (Equiv.addLeft j) (d i)] at s
    unfold b
    rw [← add_div, eq_div_iff pos.ne', add_mul, div_mul_cancel₀ _ pos.ne']
    linarith
  let f (i : G) := g i - (b i : Tor)
  have add (i j : G) : f (i+j) = f i + f j := by
    have h := congrArg (fun x : ℝ => (x : Tor)) (eqn i j)
    change ((d i j + b (i+j) : ℝ) : Tor) = ((b i + b j : ℝ) : Tor) at h
    rw [AddCircle.coe_add, AddCircle.coe_add, hd] at h
    unfold f
    rw [show g (i+j) = g i + g j + (b (i+j) : Tor) - ((b i : Tor) + (b j : Tor)) by
      rw [← h]; abel]
    abel
  have zero : f 0 = 0 := by simpa using (add 0 0).symm
  refine ⟨⟨⟨f, zero⟩, add⟩, fun i => ?_⟩
  change ‖g i - (g i - (b i : Tor))‖ ≤ δ
  have bb : |b i| ≤ δ := by
    unfold b
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => bound i j).trans
      (by simp [mul_comm]))
  rw [sub_sub_cancel, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one]; linarith)]
  exact bb
#print axioms cyclicStability
end Folk

