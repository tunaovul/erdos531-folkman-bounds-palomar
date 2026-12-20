module

public import Erdos531FolkmanBounds.Tower3.MomentDrop

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


def base (k : ℕ) := B k (Z₀ k)
def eta (k : ℕ) := Align.tol (Z₀ k)
def C (k : ℕ) := base k ^ (30*k)

theorem Zpos (k : ℕ) : 0 < Z₀ k := by unfold Z₀; positivity
theorem eta_pos (k : ℕ) : 0 < eta k := by
  unfold eta Align.tol; have := Zpos k; positivity
theorem eta_le (k : ℕ) : eta k ≤ 1 := by
  have z := Zpos k
  exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ Z₀ k from z)) (Nat.cast_nonneg _)

variable {k n L H K q a : ℕ} {β : ℝ}

theorem base_big (hk : 2 ≤ k) : 4 ≤ base k := by
  have t : 2 ≤ 2^(40*k) := Nat.le_self_pow (by omega) _
  exact (by decide : 4 ≤ 2^2).trans
    ((Nat.pow_le_pow_right (by decide) t).trans (B_big hk (Zpos k)))

theorem shorter (hk : 2 ≤ k) (size : 2^(base k ^ (n+1+2)) ≤ H) :
    ∃ K : ℕ, 0 < K ∧ H ≤ K^base k ∧ (K:ℝ) ≤ eta k * H := by
  have b := base_big hk
  have p : 0 < base k := by omega
  have u : 2^(base k ^ 2) ≤ H := (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right p (by omega))).trans size
  obtain ⟨M,lo,fit,lb⟩ := integer_window (by decide : 0 < 2) b u
  have t : Z₀ k ≤ M := (B_big hk (Zpos k)).trans (Nat.lt_two_pow_self.le.trans lo)
  have z := Zpos k
  refine ⟨M,z.trans_le t,lb,?_⟩
  rw [eta,Align.tol,div_mul_eq_mul_div,one_mul,le_div_iff₀' (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right M t).trans (by rw [← sq]; exact fit : M*M ≤ H)

variable [NeZero L] {f : ZMod L → ℝ}

def density (f : ZMod L → ℝ) (y b T : ℕ) :=
  avg (range T) fun i => f ↑(y+b*i)

/-- Upper bound on the ambient density and on every eligible progression. -/
structure Cap (f : ZMod L → ℝ) (a H D : ℕ) (β : ℝ) : Prop where
  whole : cycMean f ≤ β
  local_le : ∀ y b T : ℕ, 0 < b → 0 < T → a ∣ b → b*T ≤ a*H →
    y+b*T ≤ L → H ≤ T^D → density f y b T ≤ β

theorem cap_half (u : Cap f a H (base k^(n+1)) β) (width : q*K ≤ H)
    (lb : H ≤ K^base k) :
    Cap f (a*q) K (base k^n) β := by
  refine ⟨u.whole,?_⟩
  intro y b T bp tp div size fit long
  refine u.local_le y b T bp tp (dvd_trans (dvd_mul_right _ _) div)
    (size.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ width)) fit ?_
  rw [pow_succ, pow_mul]
  exact lb.trans (Nat.pow_le_pow_left long _)

theorem cut_density [NeZero H] (f : ZMod L → ℝ) (a y : ℕ) :
    cycMean (cut f a H y) = density f y a H := by
  rw [cyc_range]
  exact avg_congr fun i hi => by rw [cut,ZMod.val_natCast_of_lt (mem_range.mp hi)]

theorem cap_drop (hk : 2 ≤ k) [NeZero H] {y : ℕ} (u : Cap f a H (base k^(n+1)) β)
    (ha : 0 < a) (bound : y+a*H ≤ L) (lb : H ≤ K^base k) :
    Cap (cut f a H y) 1 K (base k^n) β := by
  have hh := NeZero.pos H
  constructor
  · rw [cut_density]
    exact u.local_le y a H ha hh (dvd_refl _) le_rfl bound
      (Nat.le_self_pow (pow_ne_zero _ (by have := base_big hk; omega)) _)
  intro z b T bp tp _ _ fit long
  have width : a*b*T ≤ a*H := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have inside : y+a*z+a*b*T ≤ L := by
    rw [add_assoc,mul_assoc,← mul_add]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ fit) _).trans bound
  have length : H ≤ T^(base k^(n+1)) := by
    rw [pow_succ,pow_mul]; exact lb.trans (Nat.pow_le_pow_left long _)
  apply le_trans _ (u.local_le (y+a*z) (a*b) T (by positivity) tp
    (dvd_mul_right _ _) width inside length)
  apply le_of_eq
  apply avg_congr
  intro i hi
  have h := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) bp
  rw [cut,ZMod.val_natCast_of_lt (by omega : z+b*i < H)]
  congr 2
  ring

#print axioms Zpos
#print axioms eta_pos
#print axioms eta_le
#print axioms base_big
#print axioms shorter
#print axioms cap_half
#print axioms cut_density
#print axioms cap_drop
end Folk.Moment
