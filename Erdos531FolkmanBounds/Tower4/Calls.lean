module

public import Erdos531FolkmanBounds.Tower4.Charge

/-! REPORT7 §5.2 lines 247–249. Both recursive calls and their cost. -/

@[expose] public section

noncomputable section
open Real
namespace Folk
variable {k n b J S N M : ℕ} {r A η : ℝ}

theorem flat_call {ι : Type} [Fintype ι] (m : Margins k b η r) (flat : Flat k (n+1))
    (G : ι → Input k (n+1)) (card : Fintype.card ι ≤ 100*b*k^2)
    (hs : 0 < S) (big : (innerCost k n b r)^2 ≤ logb 2 S) :
    ∃ p N : ℕ, Fits k p S N (tol r) ∧
      logb 2 S ≤ innerCost k n b r * logb 2 N ∧ ∀ i, (G i).var p N ≤ tol r := by
  have hk := m.hk
  have hb := m.hb
  have hr := m.pos
  have h : 1 ≤ 100*b*k^2 := by exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨p,N,fit,cost,all⟩ := flat.family G (by omega) (by omega) h card
    (by unfold tol; positivity : 0 < tol r) m.recSmall hs big
  refine ⟨p,N,fit,?_,all⟩
  have hn : (0:ℝ) < N := by exact_mod_cast fit.dst
  have t := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) cost
  rw [logb_rpow_eq_mul_logb_of_pos hn] at t
  exact t

theorem call_sizes {c R C s : ℝ} (hc : 1 ≤ c) (hr : 40 ≤ R) (cc : c ≤ C)
    (size : R*c^2*C ≤ s) :
    c^2 ≤ s ∧ ∀ x, s ≤ c*x → c^2 ≤ x ∧ R*C ≤ x ∧ ∀ y, x ≤ c*y → R*C ≤ y := by
  have cp : 0 < c := by linarith
  have u : 1 ≤ R*C := one_le_mul_of_one_le_of_one_le (by linarith) (hc.trans cc)
  have a : c^2 ≤ R*c*C := by
    have l : c ≤ R*C := cc.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    linarith [mul_le_mul_of_nonneg_left l cp.le]
  have b : R*C ≤ R*c*C := by linarith [le_mul_of_one_le_right (by linarith : 0 ≤ R*C) hc]
  constructor
  · linarith [le_mul_of_one_le_right (sq_nonneg c) u]
  intro x h
  have t : R*c*C ≤ x := le_of_mul_le_mul_left (by linarith) cp
  refine ⟨a.trans t,b.trans t,fun y hy => le_of_mul_le_mul_left ?_ cp⟩
  linarith

theorem both_calls (m : Margins k b η r) (h : Budget k b η r A J)
    (nk : n+2 ≤ k) (flat : Flat k (n+1)) (G : Fin b → Input k (n+1)) (Z : Pairs b n → Face k n)
    (hs : 0 < S) (cc : innerCost k n b r ≤ 2^A)
    (size : charge k (innerCost k n b r)*2^A ≤ logb 2 S) :
    ∃ p q N M L : ℕ, ∃ w : Round k p q S N M L r,
      (∀ i, (Z i).Ready w) ∧ (∀ i, (G i).var p N ≤ η) ∧
      logb 2 S ≤ charge k (innerCost k n b r)*logb 2 N ∧
      logb 2 S ≤ charge k (innerCost k n b r)*logb 2 L := by
  let c := innerCost k n b r
  have hc : 1 ≤ c := inner_unit m
  have cp : 0 < c := by linarith
  have a := call_sizes hc (reserve_big h.hk) cc size
  obtain ⟨p,N,f,cs,g⟩ := flat_call m flat (firstList G Z hs) (first_count b nk) hs a.1
  obtain ⟨bigN,largeN,nextM⟩ := a.2 _ cs
  obtain ⟨q,M,e,cn,v⟩ := flat_call m flat (fun i => ((Z i).zoom p).derived f.dst none)
    (second_count b nk) f.dst bigN
  have largeM := nextM _ cn
  obtain ⟨L,hl,cm,last⟩ := final_length h e.dst largeM
  let w : Round k p q S N M L r := ⟨h.pos,h.small,reserve_scale h f.dst largeN,
    reserve_scale h e.dst largeM,f,e,m.err,last⟩
  have u := w.tiny.trans w.thin
  refine ⟨p,q,N,M,L,w,fun i => ⟨fun t => (g (.inr (i,t))).trans u,(v i).trans u⟩,
    fun i => (g (.inl i)).trans m.recLe,?_,?_⟩
  · apply cs.trans
    exact mul_le_mul_of_nonneg_right (charge_ge h.hk hc)
      (logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N from f.dst)))
  change logb 2 S ≤ reserve k*c^2*logb 2 L
  calc
    _ ≤ c*(c*(40*logb 2 L)) := cs.trans (mul_le_mul_of_nonneg_left
      (cn.trans (mul_le_mul_of_nonneg_left cm cp.le)) cp.le)
    _ = 40*(c^2*logb 2 L) := by ring
    _ ≤ _ := by
      rw [mul_assoc (reserve k)]
      exact mul_le_mul_of_nonneg_right (reserve_big h.hk) (mul_nonneg (sq_nonneg c)
        (logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ L from hl))))
#print axioms both_calls
end Folk
