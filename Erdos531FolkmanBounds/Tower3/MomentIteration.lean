module

public import Erdos531FolkmanBounds.Tower3.MomentCommon

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


variable {k m R H W D : ℕ}

theorem divisor_mono (h : m ≤ k) (hw : 0 < W) :
    divisor k m 1 W ≤ divisor k k 1 W := by
  unfold divisor X
  apply Nat.pow_le_pow_right (by positivity)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem descend_size {T : ℕ} (hd : 0 < D)
    (big : 2^(D^(m+1+2)) ≤ H) (small : H ≤ T^D) :
    2^(D^(m+2)) ≤ T := by
  apply le_of_pow_le_pow_left₀ hd.ne' (Nat.zero_le _)
  rw [← pow_mul,← pow_succ,show m+2+1 = m+1+2 by omega]
  exact big.trans small

theorem long_enough {T : ℕ} (hd : 0 < D) (big : 2^(D^(m+2)) ≤ T) :
    D ≤ T :=
  Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
    (Nat.le_self_pow (by omega) D)).trans big)

theorem Parent.iterate (hk : 2 ≤ k) (hr : 2 ≤ R) (hw : 5*R^2 < W) (w : 2^20 ≤ W)
    (hd : 20 ≤ D) (rd : R^2 ≤ D) (cost : divisor k k 1 W ≤ D)
    (mk : m ≤ k) (big : 2^(D^(m+2)) ≤ H) (P : Parent m) :
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧ (q*M)^10 ≤ H ∧ H ≤ M^(D^(m+1)) ∧
      P.sqMean H ≤ (P.mean q M)^2 + m*(22*Align.tol R) := by
  have dp : 0 < D := by omega
  have rp : 0 < R := by omega
  induction m generalizing H with
  | zero =>
    obtain ⟨M,lo,fit,lb⟩ := integer_window (by decide : 0 < 10) hd big
    refine ⟨1,M,one_pos,lt_of_lt_of_le (by positivity) lo,by simpa using fit,
      by simpa using lb,?_⟩
    simp only [sqMean,mean,vec_zero,scale,stretch_one,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ m ih =>
    have c := (divisor_mono (by omega : m ≤ k) (by omega : 0 < W)).trans cost
    have hh : 0 < H := lt_of_lt_of_le (by positivity) big
    have size : 2^(divisor k m 1 W ^ 2) ≤ H := by
      apply le_trans _ big
      exact Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_left c 2).trans
        (Nat.pow_le_pow_right dp (by omega)))
    have next (g : Grid k m H (divisor k m 1 W)) : 2^(D^(m+2)) ≤ g.T :=
      descend_size dp big (g.lower.trans (Nat.pow_le_pow_right g.len c))
    have long (g : Grid k m H (divisor k m 1 W)) : R^2 ≤ g.T :=
      rd.trans (long_enough dp (next g))
    obtain ⟨g,e⟩ := P.one_slot hk mk rp hw w size
      (fun g => (by nlinarith : 2*R ≤ R^2).trans (long g))
    obtain ⟨p,M,hp,hm,fit,lb,h⟩ := ih (by omega) (next g) (P.reduce g.q g.len)
    refine ⟨g.q*p,M,Nat.mul_pos g.step hp,hm,?_,?_,?_⟩
    · apply le_trans _ g.upper
      rw [mul_assoc]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
        ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans fit)) _
    · rw [pow_succ D (m+1),pow_mul]
      exact g.lower.trans ((Nat.pow_le_pow_right g.len c).trans (Nat.pow_le_pow_left lb D))
    have a := P.common g.len hm hp rp (long g) fit g.q
    rw [Nat.cast_succ]
    linarith only [a,h,e]

#print axioms divisor_mono
#print axioms descend_size
#print axioms long_enough
#print axioms Parent.iterate
end Folk.Moment
