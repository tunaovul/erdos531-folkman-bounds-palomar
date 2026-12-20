module

public import Erdos531FolkmanBounds.Tower4.StableAxis

/-! REPORT7 §4 lines 194–198. Lower bound for the modulated mean
above the contribution predicted by the unmodulated mean. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

def nearSlope (N : ℕ) (r : ℝ) (z a : Tor) :=
  ‖a-z‖ ≤ r⁻¹^10000/N ∧ r⁻¹^30000/N ≤ ‖a‖

theorem high_kernel {N T : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (ht : 0 < T) (small : (T:ℝ) ≤ r^20000*N)
    (large : 2*(N:ℝ) ≤ 3*r⁻¹^20000*T) {a z : Tor} (p : nearSlope N r z a) :
    K T z * K T a + 1/2 ≤ K T (a-z) := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨u,v⟩ := p
  have h := (abs_le.mp (K_lip ht 0 (a-z))).2
  rw [K_zero ht,zero_sub,norm_neg] at h
  have b : 7*T*‖a-z‖ ≤ 7*r^10000 := by
    calc
      _ ≤ 7*(r^20000*N)*(r⁻¹^10000/N) := by gcongr
      _ = _ := by
        rw [inv_pow,show r^20000 = r^10000*r^10000 by rw [← pow_add]]
        field_simp
  have sep : r⁻¹^9000 ≤ 2*T*‖a‖ := by
    rw [div_le_iff₀ n] at v
    have j := mul_le_mul_of_nonneg_right large (norm_nonneg a)
    have i := inv_gap hr sm (show 29000 < 30000 by decide)
    rw [show r⁻¹^29000 = r⁻¹^20000 * r⁻¹^9000 by rw [← pow_add]] at i
    apply le_of_mul_le_mul_left _ (by positivity : 0 < r⁻¹^20000)
    linarith [mul_pos (show 0 < r⁻¹^20000 by positivity) (show 0 < r⁻¹^9000 by positivity)]
  have k := K_tail ht (by positivity) sep
  rw [← pow_mul,inv_pow,inv_inv] at k
  have u₁ := pow_gap hr sm (show 0 < 10000 by decide)
  have u₂ := pow_gap hr sm (show 0 < 9000*2 by decide)
  rw [pow_zero] at u₁ u₂
  linarith [mul_le_of_le_one_left (K_nn T a) (K_le T z)]

theorem signal_point {N T : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (ht : 0 < T) (small : (T:ℝ) ≤ r^20000*N)
    (large : 2*(N:ℝ) ≤ 3*r⁻¹^20000*T) (a z : Tor) :
    K T z * K T a + (1/2)*(if nearSlope N r z a then 1 else 0) ≤
      K T (a-z) + r^150 + (r^150)⁻¹ * penalty T a := by
  split
  · next p =>
      rw [mul_one]
      linarith [high_kernel hr sm hn ht small large p, pow_pos hr 150,
        mul_nonneg (by positivity : 0 ≤ (r^150)⁻¹) (penalty_nn T a)]
  have k := K_overlap ht a z (by positivity : 0 < r^150)
  rw [mul_zero,add_zero]
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs (K T (a-z)-K T z)) (K_nn T a),
    mul_le_of_le_one_left (K_nn T (a-z)) (K_le T a)]

theorem signal_row {N T : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hn : 0 < N) (ht : 0 < T) (small : (T:ℝ) ≤ r^20000*N)
    (large : 2*(N:ℝ) ≤ 3*r⁻¹^20000*T) (W : Plane) (x : ℤ) (z : Tor) (c : ℝ) :
    c*K T z + (1/2)*(W.μ x).mass (nearSlope N r z) ≤
      slice W T 1 x z + r^150 + (r^150)⁻¹*loss W T x + |(W.J T x).re-c| := by
  have h := (W.μ x).ev_mono (fun a _ => signal_point hr sm hn ht small large a z)
  rw [Law.ev_add,Law.ev_mul,Law.ev_mul,Law.ev_ind,Law.ev_add,Law.ev_add,Law.ev_mul,
    ← W.J_re] at h
  have b : K T z * (c-(W.J T x).re) ≤ |(W.J T x).re-c| :=
    (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs ((W.J T x).re-c)] :
      c-(W.J T x).re ≤ |(W.J T x).re-c|) (K_nn _ _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (K_le _ _))
  simp only [slice,one_smul,loss]
  linarith [(W.μ x).ev_const (by positivity : 0 ≤ r^150)]

theorem signal {W : Plane} {N : ℕ} {r : ℝ} {a : Tor} (t : Tests W N r) (sl : Slope W N r a) :
    let c := W.mean 1 1 N N
    let L := shrink N r 1000
    let T := shrink N r 20000
    c*base L T a + r^100/3 ≤ corr W 1 1 L T a := by
  intro c L T
  have hr := t.pos
  have sm := t.small
  have st : StableAxis W L T r c := (stable_axes t).1
  obtain ⟨ht,u,v,b⟩ := scale_bounds hr sm (show 0 < 20000 by decide)
    (show 20000 < 10^8 by decide) t.large
  have hn : 0 < N := by omega
  have h := av_mono (N := L) (fun x _ => signal_row hr sm hn ht u b W x (x • a) c)
  rw [av_add,av_left,av_left,av_add,av_add,av_add,av_const st.pos,av_left] at h
  have mass : r^100 ≤ av L (fun x => (W.μ x).mass (nearSlope N r (x • a))) := sl.2
  have p := mul_le_mul_of_nonneg_left st.penalty (by positivity : 0 ≤ (r^150)⁻¹)
  rw [show r^470 = r^150*r^320 by rw [← pow_add],inv_mul_cancel_left₀ (by positivity)] at p
  change c * base L T a + _ ≤ av L (fun x => slice W T 1 x (x • a)) + r^150 +
    (r^150)⁻¹ * av L (loss W T) + _ at h
  have e : corr W 1 1 L T a = av L (fun x => slice W T 1 x (x • a)) := by simp [corr]
  rw [e]
  linarith [st.close,pow_gap hr sm (show 100 < 150 by decide),
    pow_gap hr sm (show 100 < 320 by decide),pow_gap hr sm (show 100 < 470 by decide),pow_pos hr 100]
#print axioms signal
end Folk
