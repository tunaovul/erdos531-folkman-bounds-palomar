module

public import Erdos531FolkmanBounds.Tower4.Slices

/-! REPORT7 §5.2 line 260. Find a common step on positive mass
and transfer the planar gain to the prescribed weights. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def options (r : ℝ) := Icc 1 ⌊r⁻¹^300⌋₊
def middle (M : ℕ) (r : ℝ) := shrink (mLen M) r 1000
def Wins (W : Plane) (N Q P M : ℕ) (r : ℝ) (l : ℕ) :=
  W.mean 1 1 N N + r^260 ≤ W.mean (l*Q) P (middle M r) (middle M r)

theorem Slices.common {α : Type} {μ : Law α} {W : α → Plane} {N Q P M : ℕ} {r : ℝ}
    (h : Slices μ W N Q P M r) :
    ∃ l ∈ options r, r^310 ≤ μ.mass (fun x => Wins (W x) N Q P M r l) := by
  have p := h.pos
  by_contra! fail
  have a := h.many.trans (μ.mass_mono (q := fun x => ∃ l ∈ options r, Wins (W x) N Q P M r l)
    (fun x hx => by
      obtain ⟨l,lp,ls,b⟩ := hx
      exact ⟨l,mem_Icc.mpr ⟨lp,Nat.le_floor ls⟩,b⟩))
  have b := a.trans (Slices.union_const (options r) (fun l x => Wins (W x) N Q P M r l)
    (fun l m => (fail l m).le))
  have c : ((options r).card:ℝ) ≤ r⁻¹^300 := by
    simpa [options,Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ r⁻¹^300)
  have d := b.trans (mul_le_mul_of_nonneg_right c (pow_nonneg p.le _))
  rw [inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_succ'] at d
  linarith [pow_gap p h.small (show 300+1 < 310 by decide),pow_pos p 310]

theorem Wins.upgrade {W : Plane} {N q M L l k a b : ℕ} {r : ℝ}
    (win : Wins W N (q^a) (q^b) M r l) (ap : 1 ≤ a) (ak : a ≤ k) (bk : b ≤ k)
    (fit : Fits k l (middle M r) L (ζr r)) :
    W.mean 1 1 N N + r^260 ≤ W.mean ((q*l)^a) ((q*l)^b) L L + 4*ζr r := by
  have e : l*q^a*l^(a-1) = (q*l)^a := by
    rw [mul_pow,mul_comm l,mul_assoc,← pow_succ',Nat.sub_add_cancel ap]
  have t := mean_move W (l*q^a) (q^b) fit.src fit.src fit.dst fit.dst fit.nn
    (Or.inr (fit_pow fit.step fit.fit (show a-1 ≤ k by omega)) : Move _ _ (l^(a-1)) _)
    (Or.inr (fit_pow fit.step fit.fit bk) : Move _ _ (l^b) _)
  rw [e,← mul_pow] at t
  exact win.trans t

theorem Slices.benefit {α : Type} {μ : Law α} {W : α → Plane} {N q M L l k a b : ℕ}
    {r : ℝ} (h : Slices μ W N (q^a) (q^b) M r)
    (ap : 1 ≤ a) (ak : a ≤ k) (bk : b ≤ k) (fit : Fits k l (middle M r) L (ζr r))
    (full : Fits k (q*l) N L (ζr r))
    (good : r^310 ≤ μ.mass (fun x => Wins (W x) N (q^a) (q^b) M r l)) :
    μ.ev (fun x => (W x).mean 1 1 N N) + r^571 ≤
    μ.ev (fun x => (W x).mean ((q*l)^a) ((q*l)^b) L L) := by
  classical
  let A x := Wins (W x) N (q^a) (q^b) M r l
  have t := μ.ev_mono (f := fun x => (W x).mean 1 1 N N + r^260*(if A x then 1 else 0))
    (g := fun x => (W x).mean ((q*l)^a) ((q*l)^b) L L + 4*ζr r) (fun x _ => by
      by_cases w : A x
      · rw [ite_eq_left w,mul_one]
        exact Wins.upgrade w ap ak bk fit
      rw [ite_eq_right w,mul_zero,add_zero]
      exact mean_contract (W x) full.src full.src full.dst full.dst full.nn
        (Or.inr (fit_pow full.step full.fit ak)) (Or.inr (fit_pow full.step full.fit bk)))
  rw [Law.ev_add,Law.ev_mul,Law.ev_ind,Law.ev_add] at t
  have p := h.pos
  have b' := mul_le_mul_of_nonneg_left good (pow_nonneg p.le 260)
  rw [← pow_add] at b'
  have u := μ.ev_const (by positivity : 0 ≤ 4*ζr r)
  unfold A at t
  unfold ζr at u t
  linarith [pow_gap p h.small (show 260+310 < 571 by decide),
    pow_gap p h.small (show 571 < 10^8 by decide),pow_pos p (10^8)]
#print axioms Slices.common
#print axioms Slices.benefit
end Folk
