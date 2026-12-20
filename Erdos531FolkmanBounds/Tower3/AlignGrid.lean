module

public import Erdos531FolkmanBounds.Tower3.AlignThird

/-! Composing windows and accounting for the final square root. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

namespace Grid
variable {k m H D B W R : ℕ} (g : Grid k m H D)

theorem width : g.q^k*g.T ≤ H :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans g.upper

theorem size : g.T ≤ H :=
  (Nat.le_mul_of_pos_left g.T (pow_pos g.step k)).trans g.width

theorem square (hk : 1 ≤ k) : (g.q*g.T)^2 ≤ H := by
  apply le_trans _ g.upper
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right g.T ((pow_one g.q).symm.le.trans (Nat.pow_le_pow_right g.step hk))) 2).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos g.step k) g.len) (by decide))

def chain (h : Grid k m g.T B) : Grid k m H (B*D) where
  w := g.atIndex h.w
  q := g.q*h.q
  T := h.T
  step := Nat.mul_pos g.step h.step
  len := h.len
  upper := by
    rw [mul_pow g.q h.q, mul_assoc]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.width) 10).trans g.upper
  lower := by
    rw [pow_mul]
    exact g.lower.trans (Nat.pow_le_pow_left h.lower _)

theorem chain_at (h : Grid k m g.T B) (v : Tup m) :
    (g.chain h).atIndex v = g.atIndex (h.atIndex v) := by
  funext i
  simp [atIndex,affine,chain]
  ring

def frame (d : ℤ) : Frame m where
  d := d
  u := g.w
  Q := g.q
  V := g.T.sqrt.sqrt
  L := g.T
  step := g.step
  horiz := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr g.len)
  vert := g.len

theorem provision_cost (hk : 1 ≤ k) (large : 2*W ≤ g.T) (hw : 0 < W) :
    2*(g.q : ℝ)*g.T.sqrt.sqrt/H ≤ 1/(W : ℝ) := by
  have hh : 0 < H := g.len.trans_le g.size
  have h : 2*g.q*g.T.sqrt.sqrt*W ≤ H := by
    calc
      _ = g.q * g.T.sqrt.sqrt * (2*W) := by ring
      _ ≤ g.q * g.T * (g.q*g.T) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)))
        (large.trans (Nat.le_mul_of_pos_left _ g.step))
      _ ≤ H := by rw [← sq]; exact g.square hk
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

theorem radius (large : 2 ≤ g.T) :
    1/(g.T : ℝ)^2 + (g.q : ℝ)^k/H ≤ 1/(g.T.sqrt : ℝ)^2 := by
  have hl := g.len
  have hh := hl.trans_le g.size
  have hs := Nat.sqrt_pos.mpr hl
  have b : (g.q : ℝ)^k / H ≤ 1/(g.T : ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have u : g.q^k*g.T^2 ≤ H := by
      apply le_trans _ g.upper
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
        (Nat.pow_le_pow_right hl (by decide))
    exact_mod_cast u
  apply (add_le_add_right b _).trans
  rw [← two_mul,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have u : 2*g.T.sqrt^2 ≤ g.T^2 := by
    rw [sq g.T]
    exact Nat.mul_le_mul large (Nat.sqrt_le' _)
  exact_mod_cast u

theorem fourth (hk : 1 ≤ k) : g.q*g.T ≤ H.sqrt.sqrt := by
  rw [Nat.le_sqrt',Nat.le_sqrt',← pow_mul]
  apply le_trans _ g.upper
  have b : g.q ≤ g.q^k := (pow_one g.q).symm.le.trans (Nat.pow_le_pow_right g.step hk)
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ b) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos g.step k) g.len) (by decide))

theorem last_cost (hk : 1 ≤ k) (hw : 0 < W) (large : 2*(m+1)*W ≤ g.T.sqrt) :
    2*(g.q : ℝ)*g.T.sqrt/H.sqrt.sqrt + 2*m*(g.T.sqrt : ℝ)/g.T ≤ 1/(W : ℝ) := by
  have hl := g.len
  have hs := Nat.sqrt_pos.mpr hl
  have hv := (Nat.mul_pos g.step hl).trans_le (g.fourth hk)
  have b : 2*(g.q : ℝ)*g.T.sqrt/H.sqrt.sqrt ≤ 2*(g.T.sqrt : ℝ)/g.T := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (g.q : ℝ)*g.T ≤ H.sqrt.sqrt := by exact_mod_cast g.fourth hk
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(g.T.sqrt : ℝ))]
  apply (add_le_add_left b _).trans
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have u : g.T.sqrt*(2*(m+1)*W) ≤ g.T :=
    (Nat.mul_le_mul_left _ large).trans (Nat.sqrt_le _)
  have h : (g.T.sqrt:ℝ)*(2*(m+1)*W) ≤ g.T := by exact_mod_cast u
  linarith only [h]

theorem sqrt_cube {T : ℕ} (h : 2 ≤ T.sqrt) : T ≤ T.sqrt^3 := by
  have b := Nat.sqrt_le_add T
  have c : 2*T.sqrt ≤ T.sqrt*T.sqrt := Nat.mul_le_mul_right _ h
  have d := Nat.mul_le_mul_left (T.sqrt*T.sqrt) h
  nlinarith

theorem room (d : ℤ) (hk : 1 ≤ k) (hw : 0 < W)
    (budget : 3*(B*D) ≤ R) (large : ∀ h : Grid k m g.T B, 2*(m+1)*W ≤ h.T.sqrt) :
    (g.frame d).Room k H R B (1 / W) := by
  have two (h : Grid k m g.T B) : 2 ≤ h.T.sqrt :=
    (Nat.le_mul_of_pos_right 2 (by omega : 0 < m+1)).trans
      ((Nat.le_mul_of_pos_right _ hw).trans (large h))
  constructor
  · intro h
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sqrt_le_self h.T)) 10).trans
      (g.chain h).upper
  · intro h
    have a := two h
    apply (g.chain h).lower.trans
    change h.T^(B*D) ≤ _
    apply (Nat.pow_le_pow_left (sqrt_cube a) (B*D)).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) budget
  · intro h
    exact (g.chain h).radius ((two h).trans (Nat.sqrt_le_self _))
  · intro h
    exact h.last_cost hk hw (large h)

#print axioms width
#print axioms size
#print axioms square
#print axioms chain_at
#print axioms provision_cost
#print axioms radius
#print axioms fourth
#print axioms last_cost
#print axioms sqrt_cube
#print axioms room
end Grid
end Folk.Align
