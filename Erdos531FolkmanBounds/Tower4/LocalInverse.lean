module

public import Erdos531FolkmanBounds.Tower4.LocalGrid

/-! REPORT7 §6, (8). Local inverse theorem with the stated threshold. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

theorem local_partition {k X i n H : ℕ} {f : ℕ → ℝ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) (a : i+(n+1) = k) (r : Room k X i (n+1) H)
    (hf : ∀ j, |f j| ≤ 1) (supp : ∀ j, j ∉ Icc 1 H → f j = 0)
    (big : u k i ≤ U (n+1) (8*k*H) f) :
    Quota X (bigB k) f (Icc 1 H) (retained k i * H) (n*allowance k*H) := by
  induction n generalizing i H f with
  | zero => omega
  | succ n ih =>
    obtain ⟨q,M,Z,g⟩ := local_grid hk hn a r hf supp big
    have long := g.room.long hk (by omega)
    have nn : 0 ≤ n*allowance k := mul_nonneg (Nat.cast_nonneg _) (allowance_pos hk).le
    have child (y : ℕ) (hy : y ∈ goodStarts f q H Z M (n+1) (u k i)) :
        Quota X (bigB k) f (window q Z y) (retained k (i+1)*Z) (n*allowance k*Z) := by
      by_cases z : n = 0
      · subst n
        have eq : Z = M := by simp [g.length,winLen]
        have w := (mem_filter.mp hy).2
        rw [← eq] at w
        exact first_layer g.qp g.room.pos long nn ((retained_last hk (by omega)).trans w) hf
      have b := g.good hk (by omega) (by omega) hy
      exact (ih (i := i+1) (by omega) (by omega) g.room (window_bound hf q y Z)
        (window_support f q y Z) b).window g.qp
    have t := paste g.qp g.room.pos long (retained_pos hk (i+1)).le nn
      g.boundary (filter_subset _ _) g.many child
    apply t.weaken (mul_le_mul_of_nonneg_right (retained_step hk i) (Nat.cast_nonneg H))
    rw [Nat.cast_succ,add_mul (n:ℝ) 1,one_mul]

theorem localInverse : LocalInverse := by
  intro k H f hk size hf supp big
  let n := k-1
  have hn : 1 ≤ n := by unfold n; omega
  have eq : n+1 = k := Nat.sub_add_cancel (by omega)
  have r : Room k H 0 (n+1) H := by rw [eq]; exact Room.start hk size
  have b : u k 0 ≤ U (n+1) (8*k*H) f := by rw [eq]; exact big
  have p := local_partition hk hn (by omega) r hf supp b
  change Quota H (bigB k) f (Icc 1 H) (H*u k k) (H*u k k^3)
  apply p.weaken
  · rw [mul_comm (H:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [retained,le_div_iff₀ (u_pos hk _)]
    exact mul_le_of_le_one_right (u_pos hk k).le (u_unit hk _)
  rw [mul_comm (H:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [allowance,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (u k k^3)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ k by omega))
    (pow_nonneg (u_pos hk k).le _)

#print axioms localInverse
end Folk
