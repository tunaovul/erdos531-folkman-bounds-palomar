module

public import Erdos531FolkmanBounds.Tower4.SmallShift

/-! REPORT7 §4 lines 215–217. The two kernels cannot both be large
at a far centre. The exceptional centres cost at most their mass. -/

@[expose] public section

noncomputable section
namespace Folk

def hit (T : ℕ) (r : ℝ) (z : Tor) : ℝ := if ‖z‖ ≤ r⁻¹^200/T then 1 else 0

theorem either_far {T : ℕ} (ht : 0 < T) {r : ℝ} (hr : 0 < r)
    {z : Tor} (far : r⁻¹^200/T < ‖z‖) (a : Tor) :
    K T a ≤ r^400 ∨ K T (a-z) ≤ r^400 := by
  have h (b : Tor) (m : r⁻¹^200 ≤ 2*T*‖b‖) : K T b ≤ r^400 := by
    have u := K_tail ht (by positivity) m
    rwa [← pow_mul,inv_pow,inv_inv] at u
  have t : (0:ℝ) < T := by exact_mod_cast ht
  rw [div_lt_iff₀ t] at far
  by_cases e : r⁻¹^200 ≤ 2*T*‖a‖
  · exact Or.inl (h _ e)
  have b := norm_sub_le a (a-z)
  rw [sub_sub_cancel] at b
  exact Or.inr (h _ (by linarith [mul_le_mul_of_nonneg_left b t.le]))

theorem rare_kernel {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {T M p : ℕ} (ht : 0 < T) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000*T)
    (z : Tor) (tiny : M*‖p • z‖ ≤ r^400) (a : Tor) :
    K T a + K T (a-z) ≤ K M (p • a) + (hit T r z + r^300) := by
  have g := kernel_compare hr sm ht hm fit a
  have b := kernel_shift hr sm ht hm fit a z tiny
  have e := penalty_nn T a
  have d (n : ℕ) (m : 300 < n) := pow_gap hr sm m
  have p₁ := pow_pos hr 300
  have p₂ := d 490 (by decide)
  have p₃ := d 400 (by decide)
  have p₄ := d 390 (by decide)
  unfold hit
  split
  · linarith [K_le T (a-z)]
  next h =>
    rcases either_far ht hr (lt_of_not_ge h) a with k|k <;> linarith

theorem rare_row {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {T M p : ℕ} (ht : 0 < T) (hm : 0 < M) (fit : (p:ℝ)*M ≤ r^1000*T)
    (W : Plane) (x : ℤ) (z : Tor) (tiny : M*‖p • z‖ ≤ r^400) :
    slice W T 1 x 0 + slice W T 1 x z ≤ slice W M p x 0 + (hit T r z + r^300) := by
  have h := (W.μ x).ev_mono fun a _ => rare_kernel hr sm ht hm fit z tiny a
  rw [Law.ev_add, Law.ev_add] at h
  have n : 0 ≤ hit T r z := by unfold hit; split <;> norm_num
  simp only [slice,one_smul,sub_zero]
  exact h.trans (add_le_add le_rfl ((W.μ x).ev_const (by positivity)))

theorem mean_resize (W : Plane) {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    {m M : ℕ} (h : 0 < m) (hm : 0 < M) (fit : (M:ℝ) ≤ r^1000*m) (q p : ℕ) :
    W.mean q p m M ≤ W.mean q p M M + r^490 := by
  rw [mean_swap,mean_swap W q p M,← corr_zero,← corr_zero W.dual p q M M]
  unfold corr
  rw [← av_const hm (r^490),← av_add]
  apply av_mono
  intro x _
  simp only [slice,smul_zero,sub_zero]
  apply le_trans _ (add_le_add le_rfl ((W.dual.μ (p*x)).ev_const
    (by positivity : 0 ≤ r^490)))
  rw [← Law.ev_add]
  apply Law.ev_mono
  intro a _
  have u := kernel_compare hr sm h hm (p := 1) (by simpa using fit) (q • a)
  rw [one_smul] at u
  exact (le_add_of_nonneg_right (penalty_nn _ _)).trans u

theorem rare_gain {W : Plane} {N : ℕ} {r : ℝ} {a : Tor}
    (t : Tests W N r) (sl : Slope W N r a)
    {q p m M : ℕ} (h : 0 < m) (hm : 0 < M) (fit : (M:ℝ) ≤ r^1000*m)
    (fq : (q:ℝ)*m ≤ r^1000*shrink N r 1000)
    (fp : (p:ℝ)*M ≤ r^1000*shrink N r 20000)
    (tiny : ∀ x ∈ box m, M*‖p • (((q:ℤ)*x) • a)‖ ≤ r^400)
    (few : av m (fun x => hit (shrink N r 20000) r (((q:ℤ)*x) • a)) ≤ r^120) :
    W.mean 1 1 N N + r^260 ≤ W.mean q p M M := by
  have hr := t.pos
  have sm := t.small
  let L := shrink N r 1000
  let T := shrink N r 20000
  let c := W.mean 1 1 N N
  have st : StableAxis W L T r c := (stable_axes t).1
  have sum : corr W q 1 m T 0 + corr W q 1 m T a ≤ corr W q p m M 0 + (r^120+r^300) := by
    have b := av_mono (N := m) fun x hx =>
      rare_row hr sm st.inner hm fp W (q*x) (((q:ℤ)*x) • a) (tiny x hx)
    rw [av_add,av_add,av_add,av_const h] at b
    simp only [corr,smul_zero] at b ⊢
    exact b.trans (add_le_add le_rfl (add_le_add few le_rfl))
  rw [corr_zero,corr_zero W q p] at sum
  have d := corr_right W hr sm st.pos h fq st.inner 1 0
  rw [corr_zero,corr_zero] at d
  have f := corr_right W hr sm st.pos h fq st.inner 1 a
  have s : c*base L T a + r^100/3 ≤ corr W 1 1 L T a := signal t sl
  have cpos : 0 ≤ c := by
    unfold c
    rw [← corr_zero]
    exact av_nn fun _ _ => slice_pos _ _ _ _ _
  have pos : 0 ≤ base L T a := av_nn fun _ _ => K_nn _ _
  change c + _ ≤ _
  linarith only [s,st.lower,sum,d,f,mul_nonneg cpos pos,mean_resize W hr sm h hm fit q p,
    pow_gap hr sm (show 100 < 260 by decide),pow_gap hr sm (show 100 < 490 by decide),
    pow_gap hr sm (show 100 < 120 by decide),pow_gap hr sm (show 100 < 300 by decide),
    pow_gap hr sm (show 100 < 470 by decide),pow_pos hr 100]
#print axioms rare_gain
end Folk
