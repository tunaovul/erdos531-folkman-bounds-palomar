module

public import Erdos531FolkmanBounds.Tower4.Signal

/-! REPORT7 §4 line 213. Gain on an axis when all shifted centres
become small under the new dilation. -/

@[expose] public section

namespace Folk

theorem small_row {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {T M p : ℕ} (ht : 0 < T) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000*T)
    (W : Plane) (x : ℤ) (z : Tor) (c : ℝ) (tiny : M*‖p • z‖ ≤ r^400) :
    (W.J T x).re + slice W T 1 x z ≤ slice W M p x 0 + c*K T z +
      (1+(r^150)⁻¹)*loss W T x + 2*r^150 + |(W.J T x).re-c| := by
  have h := (W.μ x).ev_mono (fun a _ => kernel_both hr sm ht hm fit a z tiny)
  rw [Law.ev_add,Law.ev_add,Law.ev_add,Law.ev_add,Law.ev_mul,Law.ev_mul,← W.J_re] at h
  have b : K T z * ((W.J T x).re-c) ≤ |(W.J T x).re-c| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (K_nn _ _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (K_le _ _))
  simp only [slice,one_smul,sub_zero,loss]
  linarith [(W.μ x).ev_const (by positivity : 0 ≤ 2*r^150)]

theorem small_gain {r c : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {W : Plane} {L T M p : ℕ} (st : StableAxis W L T r c)
    (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000*T) {a : Tor}
    (sig : c*base L T a + r^100/3 ≤ corr W 1 1 L T a)
    (tiny : ∀ x ∈ box L, M*‖p • (x • a)‖ ≤ r^400) :
    c + r^110 ≤ W.mean 1 p L M := by
  have h := av_mono (N := L) (fun x hx =>
    small_row hr sm st.inner hm fit W x (x • a) c (tiny x hx))
  rw [av_add,av_add,av_add,av_add,av_add,av_left,av_left,av_const st.pos] at h
  have b := st.lower
  rw [mean_eq] at b
  have e : W.mean 1 p L M = av L (fun x => slice W M p x 0) := by
    rw [← corr_zero]; simp [corr]
  rw [e]
  simp only [corr,Nat.cast_one,one_mul,base] at sig
  have u := mul_le_mul_of_nonneg_left st.penalty
    (by positivity : 0 ≤ (r^150)⁻¹)
  rw [show r^470 = r^150*r^320 by rw [← pow_add],inv_mul_cancel_left₀ (by positivity)] at u
  linarith [st.penalty,st.close,pow_gap hr sm (show 100 < 110 by decide),
    pow_gap hr sm (show 100 < 150 by decide),pow_gap hr sm (show 100 < 320 by decide),
    pow_gap hr sm (show 100 < 470 by decide),pow_pos hr 100]

theorem frequent_gain {W : Plane} {N : ℕ} {r : ℝ} {a : Tor}
    (t : Tests W N r) (sl : Slope W N r a)
    {q p M : ℕ} (hm : 0 < M)
    (fq : (q:ℝ)*M ≤ r^1000*shrink N r 1000)
    (fp : (p:ℝ)*M ≤ r^1000*shrink N r 20000)
    (tiny : ∀ x ∈ box (shrink N r 20000), M*‖q • (x • a)‖ ≤ r^400) :
    W.mean 1 1 N N + r^260 ≤ W.mean q p M M := by
  have sig := signal t sl
  dsimp only at sig
  rw [base_swap,corr_swap] at sig
  have g := small_gain t.pos t.small (stable_axes t).2 hm fq sig tiny
  rw [← mean_swap W] at g
  have d := corr_down W t.pos t.small (stable_axes t).1.inner hm fp hm q 0
  rw [corr_zero,corr_zero] at d
  linarith [pow_gap t.pos t.small (show 110 < 260 by decide),
    pow_gap t.pos t.small (show 110 < 490 by decide), pow_pos t.pos 110]
#print axioms frequent_gain
end Folk
