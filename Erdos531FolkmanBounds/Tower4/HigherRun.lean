module

public import Erdos531FolkmanBounds.Tower4.Calls

/-! REPORT7 §5.2. Iterate until all inputs have small variance.
The first recursive shrink already supplies the requested total diameter,
so a separate preliminary shrink is unnecessary. -/

@[expose] public section

noncomputable section
open Real
namespace Folk

variable {k n b J S : ℕ} {η r A : ℝ}

theorem many_stop (h : Budget k b η r A J) : 12*(b:ℝ)*k < J*(τr r/2) := by
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast h.hk
  have b1 : 1 ≤ (b:ℝ) := by exact_mod_cast h.hb
  have a : 24*(k:ℝ) < 300*k^2 := by nlinarith
  unfold τr
  have t : 300*(b:ℝ)*k^2 ≤ J*r^(10^7:ℕ) := h.rounds
  have u := mul_lt_mul_of_pos_left a (by linarith : (0:ℝ) < b)
  rw [← mul_div_assoc,lt_div_iff₀ (by norm_num : (0:ℝ)<2)]
  exact lt_of_lt_of_le (by linarith only [u] : 12*(b:ℝ)*k*2 < 300*b*k^2) t

theorem higher_run (h : Budget k b η r A J) (m : Margins k b η r)
    (nk : n+2 ≤ k) (flat : Flat k (n+1))
    (bound : charge k (innerCost k n b r) ^ (J+1) ≤ 2^A)
    (G : Fin b → Input k (n+1)) (Z : Pairs b n → Face k n)
    (big : ((2:ℝ)^A)^2 ≤ logb 2 S) :
    ∃ u N : ℕ, 0 < u ∧ 0 < N ∧ (S:ℝ) ≤ (N:ℝ)^((2:ℝ)^A) ∧
      (u:ℝ)^k*N ≤ η*S ∧ (∀ i, (G i).var u N ≤ η) ∧
      ∀ i, ((Z i).zoom u).gap N ≤ 200*r := by
  let c := innerCost k n b r
  let D := charge k c
  let C := (2:ℝ)^A
  have cp : 0 < C := by unfold C; positivity
  have hc : 1 ≤ c := inner_unit m
  have hd := charge_ge h.hk hc
  have one : 1 ≤ D := hc.trans hd
  have cc : c ≤ C := hd.trans ((pow_one D).symm.le.trans
    ((pow_le_pow_right₀ one (by omega : 1 ≤ J+1)).trans bound))
  have hs : 0 < S := by
    by_contra! z
    rw [show S = 0 by omega,Nat.cast_zero,logb_zero] at big
    exact (sq_pos_of_pos cp).not_ge big

  by_contra fail
  have run (j : ℕ) (hj : j ≤ J) :
      ∃ u T : ℕ, 0 < u ∧ 0 < T ∧ logb 2 S ≤ D^j*logb 2 T ∧ (u:ℝ)^k*T ≤ S ∧
        (j:ℝ)*(τr r/2) ≤ totalScore (fun i => (Z i).zoom u) T := by
    induction j with
    | zero =>
      refine ⟨1,S,Nat.one_pos,hs,by simp,by simp,?_⟩
      rw [Nat.cast_zero,zero_mul]
      exact (total_bounds _ nk hs).1
    | succ j ih =>
      obtain ⟨u,T,hu,ht,spent,diam,score⟩ := ih (by omega)
      have room := iter_room one cp bound big (by omega : j ≤ J) spent
      let Y (i : Pairs b n) := (Z i).zoom u
      obtain ⟨p,q,N,M,L,w,ready,lower,ln,ll⟩ := both_calls m h nk flat
        (fun i => (G i).rescale u) Y ht cc room
      have lognext (t : ℕ) (a : logb 2 T ≤ D*logb 2 t) :
          logb 2 S ≤ D^(j+1)*logb 2 t := by
        rw [pow_succ,mul_assoc]
        exact spent.trans (mul_le_mul_of_nonneg_left a (pow_nonneg (by linarith) _))
      have bad : ∃ i, 200*r < ((Y i).zoom p).gap N := by
        by_contra! good
        have dp := (pow_le_pow_right₀ one (by omega : j+1 ≤ J+1)).trans bound
        refine fail ⟨u*p,N,Nat.mul_pos hu w.a.step,w.a.dst,
          log_finish hs w.a.dst dp (lognext N ln),?_,?_,?_⟩
        · rw [Nat.cast_mul,mul_pow,mul_assoc]
          apply le_trans (mul_le_mul_of_nonneg_left w.a.fit (by positivity))
          rw [mul_left_comm]
          exact (mul_le_mul_of_nonneg_left diam w.a.nn).trans
            (mul_le_mul_of_nonneg_right m.recLe (Nat.cast_nonneg S))
        · intro i
          simpa only [Input.var_rescale] using lower i
        intro i
        rw [← Face.zoom_mul]
        exact good i
      obtain ⟨l,hl,gain⟩ := total_gain Y nk m w ready bad
      have fit := w.start.compose (w.full hl) (w.thin.trans w.one)
      refine ⟨u*(p*(q*l)),L,Nat.mul_pos hu fit.step,fit.dst,lognext L ll,?_,?_⟩
      · rw [Nat.cast_mul,mul_pow,mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (fit.fit.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (w.thin.trans w.one)))
          (by positivity : 0 ≤ (u:ℝ)^k)).trans diam
      rw [Nat.cast_succ,add_mul,one_mul]
      simp only [Y,Face.zoom_mul] at gain
      exact (add_le_add score le_rfl).trans gain
  obtain ⟨u,T,_,ht,_,_,score⟩ := run J le_rfl
  exact (many_stop h).not_ge (score.trans (total_bounds _ nk ht).2)
#print axioms higher_run
end Folk
