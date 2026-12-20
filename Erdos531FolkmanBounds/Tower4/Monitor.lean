module

public import Erdos531FolkmanBounds.Tower4.Margins

/-! REPORT7 §5 lines 229–233. The sum of the two moments of the
six tests over the selected faces. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

abbrev Monitor (b n : ℕ) := Pairs b n × TestKind × Bool
variable {k b n S N M p q L : ℕ} {η r : ℝ}

def reading (Z : Pairs b n → Face k n) (S : ℕ) (i : Monitor b n) :=
  (Z i.1).stat i.2.1 i.2.2 S
def totalScore (Z : Pairs b n → Face k n) (S : ℕ) := ∑ i, reading Z S i

theorem monitor_count (b : ℕ) (nk : n+2 ≤ k) :
    (Fintype.card (Monitor b n):ℝ) ≤ 12*b*k := by
  have c : Fintype.card TestKind = 6 := cardinal_tests
  rw [Fintype.card_prod,face_count,Fintype.card_prod,c,Fintype.card_bool]
  exact_mod_cast (by linarith [Nat.mul_le_mul_left b nk] : b*(n+2)*(6*2) ≤ 12*b*k)

theorem total_bounds (Z : Pairs b n → Face k n) (nk : n+2 ≤ k) (hs : 0 < S) :
    0 ≤ totalScore Z S ∧ totalScore Z S ≤ 12*b*k := by
  have a (i : Monitor b n) : 0 ≤ reading Z S i ∧ reading Z S i ≤ 1 :=
    (Z i.1).stat_range hs _ _
  refine ⟨sum_nonneg fun i _ => (a i).1,?_⟩
  apply (sum_le_sum (s := univ) fun i _ => (a i).2).trans
  simpa using monitor_count b nk

theorem Fits.compose {s : ℝ} (a : Fits k p S N s) (b : Fits k q N M s) (u : s ≤ 1) :
    Fits k (p*q) S M s := by
  refine ⟨a.src,b.dst,Nat.mul_pos a.step b.step,a.nn,?_⟩
  rw [Nat.cast_mul,mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (b.fit.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) u))
    (by positivity : 0 ≤ (p:ℝ)^k)).trans a.fit

theorem total_gain (Z : Pairs b n → Face k n) (nk : n+2 ≤ k) (m : Margins k b η r)
    (h : Round k p q S N M L r) (flat : ∀ i, (Z i).Ready h)
    (bad : ∃ i, 200*r < ((Z i).zoom p).gap N) :
    ∃ l ∈ options r, totalScore Z S + τr r/2 ≤
      totalScore (fun i => (Z i).zoom (p*(q*l))) L := by
  obtain ⟨i,hi⟩ := bad
  have fail := mt ((Z i).no_stop h (by omega) (flat i)) hi.not_ge
  unfold Face.Still at fail
  push Not at fail
  obtain ⟨l,hl,t,j,raise⟩ := fail
  rw [Face.zoom_mul,Face.zoom_mul] at raise
  refine ⟨l,hl,?_⟩
  let Y i := (Z i).zoom (p*(q*l))
  let E := (2*(k:ℝ)+22)*ζr r
  have fit := h.start.compose (h.full hl) (h.thin.trans h.one)
  have e : 0 ≤ E := mul_nonneg (by positivity) fit.nn
  have loss : (2*(n:ℝ)+22)*ζr r ≤ E :=
    mul_le_mul_of_nonneg_right (by gcongr; omega) fit.nn
  let f (u : Monitor b n) := reading Y L u + E - reading Z S u
  have nn (u : Monitor b n) (_ : u ∈ (univ : Finset (Monitor b n))) : 0 ≤ f u :=
    sub_nonneg.mpr (((Z u.1).change u.2.1 u.2.2 fit.src fit.dst fit.step fit.nn fit.fit).trans
      (add_le_add le_rfl loss))
  have up : τr r ≤ f (i,t,j) := by
    change τr r ≤ ((Z i).zoom (p*(q*l))).stat t j L + E - (Z i).stat t j S
    linarith
  have bnd := up.trans (single_le_sum nn (mem_univ _))
  unfold f at bnd
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at bnd
  have c := (mul_le_mul_of_nonneg_right (monitor_count b nk) e).trans m.total
  change totalScore Z S + τr r/2 ≤ totalScore Y L
  unfold totalScore
  linarith
#print axioms total_gain
end Folk
