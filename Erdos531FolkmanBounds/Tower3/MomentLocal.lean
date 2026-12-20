module

public import Erdos531FolkmanBounds.Tower3.MomentCap

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


def loss (k n : ℕ) := (3:ℝ)^n * (10*k*eta k)

variable {k n L H a m p : ℕ} {β : ℝ}

theorem loss_base (hk : 2 ≤ k) (n : ℕ) :
    eta k ≤ 10*k*eta k ∧ 10*k*eta k ≤ loss k n := by
  have v := eta_pos k
  have g : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨le_mul_of_one_le_left v.le (by linarith),
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))⟩

theorem square_loss {x y : ℝ} (hk : 2 ≤ k) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y)
    (t : x ≤ y + loss k n) :
    x^2 + eta k ≤ y^2 + loss k (n+1) := by
  have h := loss_base hk n
  have l := h.1.trans h.2
  have pos := (eta_pos k).le.trans l
  have eq : loss k (n+1) = 3*loss k n := by unfold loss; rw [pow_succ']; ring
  rw [eq]
  rcases le_total x y with u|u
  · nlinarith [pow_le_pow_left₀ hx.1 u 2]
  nlinarith [mul_nonneg (sub_nonneg.mpr t) (add_nonneg hx.1 hy),
    mul_le_mul_of_nonneg_right (add_le_add hx.2 (u.trans hx.2)) pos]

variable [NeZero L] {f : ZMod L → ℝ}

theorem raw_zero (f : ZMod L → ℝ) (a : ℤ) (H p : ℕ) :
    raw f 0 a H p = (cycMean f)^p := by
  simp [raw,vec_zero,W,faceMean,vertices_zero]

theorem local_bound (hk : 2 ≤ k) (h : Colour f) (mk : m ≤ k)
    (eq : 2*m+p = n) (ha : 0 < a) (width : (a:ℝ)*H ≤ eta k*L)
    (size : 2^(base k^(n+2)) ≤ H) (cap : Cap f a H (base k^n) β) :
    raw f m a H (2^p) ≤ β^(2^m * 2^p) + loss k n := by
  have b := base_big hk
  have bp : 0 < base k := by omega
  have e := eta_pos k
  have bz : 0 ≤ β := h.mean.1.trans cap.whole
  induction n generalizing m p H L a with
  | zero =>
    have z : m = 0 := by omega
    subst m
    rw [raw_zero,pow_zero,one_mul]
    exact (pow_le_pow_left₀ h.mean.1 cap.whole _).trans
      (le_add_of_nonneg_right (by unfold loss; positivity))
  | succ n ih =>
    have hh : 0 < H := lt_of_lt_of_le (by positivity) size
    cases p with
    | succ p =>
      have large : 2^(base k^2) ≤ H := (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right bp (by omega))).trans size
      obtain ⟨q,T,hq,ht,fit,lb,v⟩ := M hk mk h a (2^p) large
      have qt : q*T ≤ H := by
        exact_mod_cast fit.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (eta_le k))
      have inside : ((a*q:ℕ):ℝ)*T ≤ eta k*L := by
        rw [Nat.cast_mul,mul_assoc]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast qt) (Nat.cast_nonneg _)).trans width
      have u := ih h mk (show 2*m+p = n by omega) (Nat.mul_pos ha hq) inside
        (descend_size bp size lb) (cap_half cap qt lb)
      rw [Nat.cast_mul] at u
      have r := square_loss hk (raw_range h m (a*q) (2^p) ht) (by positivity) u
      rw [pow_succ' 2 p]
      apply v.trans
      apply r.trans_eq
      rw [← pow_mul,show 2^m*2^p*2 = 2^m*(2*2^p) by ring]
    | zero =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      letI : NeZero H := ⟨hh.ne'⟩
      obtain ⟨K,kp,lb,fit⟩ := shorter hk size
      obtain ⟨y,inside,v⟩ := reduce_first h kp mk e.le (eta_le k) fit width
      have u := ih (cut_colour h a H y) (by omega : m ≤ k) (show 2*m+1 = n by omega)
        one_pos (by simpa using fit) (descend_size bp size lb) (cap_drop hk cap ha inside lb)
      rw [Nat.cast_one,pow_one] at u
      rw [pow_zero,mul_one,pow_succ 2 m]
      have l := (loss_base hk n).2
      have pos : 0 ≤ loss k n := (by positivity : (0:ℝ) ≤ 10*k*eta k).trans l
      rw [show loss k (n+1) = 3*loss k n by unfold loss; rw [pow_succ']; ring]
      linarith only [l,pos,u,v]

#print axioms loss_base
#print axioms square_loss
#print axioms raw_zero
#print axioms local_bound
end Folk.Moment
