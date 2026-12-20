module

public import Erdos531FolkmanBounds.Tower4.Axes

/-! REPORT7 §4 lines 192–198. Centering and overlap estimates under D_L. -/

@[expose] public section

namespace Folk

structure AxisScale (N L : ℕ) (r : ℝ) : Prop where
  pos : 0 < L
  upper : (L:ℝ) ≤ r^1000*N
  fit : 2*L ≤ N
  lower : 2*(N:ℝ) ≤ 3*r⁻¹^20000 * L

theorem axisScale {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r)
    (a : ℕ) (ha : 1000 ≤ a) (hb : a ≤ 20000) : AxisScale N (shrink N r a) r := by
  have hr := t.pos
  have sm := t.small
  have u : r ≤ 1 := by linarith
  obtain ⟨p,b,f,l⟩ := scale_bounds hr sm (by omega : 0 < a)
    (by omega : a < 10^8) t.large
  exact ⟨p,b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le u ha)
    (Nat.cast_nonneg _)),f,l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hr).mpr u) hb)
      (by norm_num)) (Nat.cast_nonneg _))⟩

theorem AxisScale.short {N L : ℕ} {r : ℝ} (s : AxisScale N L r) (hr : 0 < r)
    (sm : r ≤ 1/2^30) : (shrink N r 40000:ℝ) ≤ r^1000*L := by
  have h := mul_le_mul_of_nonneg_right s.lower (pow_nonneg hr.le 20000)
  rw [mul_right_comm (3*r⁻¹^20000),mul_assoc 3,inv_pow,inv_mul_cancel₀ (by positivity)] at h
  apply le_trans (Nat.floor_le (by positivity))
  have b : 2*r^20000 ≤ r^1000 := by
    linarith [pow_gap hr sm (show 1000 < 20000 by decide),pow_pos hr 20000]
  rw [show r^40000 = r^20000*r^20000 by rw [← pow_add]]
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg hr.le 20000),
    mul_le_mul_of_nonneg_right b (Nat.cast_nonneg L),
    mul_nonneg (pow_nonneg hr.le 20000) (Nat.cast_nonneg L)]

theorem AxisScale.dev {N L : ℕ} {r : ℝ} (s : AxisScale N L r) (hr : 0 < r)
    (sm : r ≤ 1/2^30) {f : ℤ → ℂ} (flat : variance N f ≤ r^(10^6:ℕ)) :
    av L (fun x => |(f x).re - (av N f).re|) ≤ r^10000 := by
  have h : variance N f ≤ (r^500000)^2 := by rw [← pow_mul]; exact flat
  have hn : 0 < N := by have := s.pos; have := s.fit; omega
  have cp : 0 ≤ 3*r⁻¹^20000 := by positivity
  have ch := av_change (by have := s.fit; omega) cp
    (fun _ m => D_comp s.pos s.fit s.lower m) (fun x => norm_nonneg (f x - av N f))
  apply le_trans _ (ch.trans (mul_le_mul_of_nonneg_left (deviation hn (by positivity) h) cp)
    |>.trans ?_)
  · apply av_mono
    intro x _
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  rw [mul_assoc,inv_pow,show r^500000 = r^20000 * r^480000 by rw [← pow_add],
    inv_mul_cancel_left₀ (by positivity)]
  linarith [pow_gap hr sm (show 10000 < 480000 by decide),pow_pos hr 480000]

structure StableAxis (W : Plane) (L T : ℕ) (r c : ℝ) : Prop where
  pos : 0 < L
  inner : 0 < T
  close : av L (fun x => |(W.J T x).re-c|) ≤ r^470
  penalty : av L (loss W T) ≤ r^470
  lower : c ≤ W.mean 1 1 L T + r^470

theorem axis_control {N L T : ℕ} {r c : ℝ} {W : Plane} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (large : r⁻¹^(10^8:ℕ) ≤ N) (s : AxisScale N L r) (u : AxisScale N T r)
    (flat : variance N (W.J N) ≤ r^(10^6:ℕ)) (hc : W.mean 1 1 N N = c)
    (b : W.mean 1 1 L T ≤ c + r^500)
    (k : W.mean 1 1 L (shrink N r 40000) ≤ c + r^500) :
    StableAxis W L T r c := by
  have hn : 0 < N := by have := s.pos; have := s.fit; omega
  have d := s.dev hr sm flat
  rw [mean_eq,av_re] at hc
  rw [hc] at d
  rw [mean_eq] at b k
  have small : ∀ a : ℕ, 470 < a → 1000000*r^a ≤ r^470 := fun a => pow_gap hr sm
  have down (x) : (W.J N x).re ≤ (W.J T x).re + r^490 :=
    (le_add_of_nonneg_right (loss_nn W N x)).trans
      (loss_bound W hr sm hn u.pos u.upper x)
  have below : c ≤ av L (fun x => (W.J T x).re) + (r^490 + r^10000) := by
    have p : av L (fun _ => c) ≤ av L (fun x => (W.J T x).re + r^490 +
        |(W.J N x).re-c|) := by
      apply av_mono
      intro x _
      linarith [down x,neg_le_abs ((W.J N x).re-c)]
    rw [av_const s.pos,av_add,av_add,av_const s.pos] at p
    linarith
  have s₁ := small 490 (by decide)
  have s₂ := small 10000 (by decide)
  have s₃ := small 500 (by decide)
  have p₁ := pow_pos hr 490
  have p₂ := pow_pos hr 10000
  have p₃ := pow_pos hr 500
  refine ⟨s.pos,u.pos,?_,?_,?_⟩
  · have p : av L (fun x => |(W.J T x).re-c|) ≤ av L
        (fun x => (W.J T x).re-c + 2*(r^490 + |(W.J N x).re-c|)) := by
      apply av_mono
      intro x _
      apply abs_le.mpr
      constructor <;> linarith [down x,neg_le_abs ((W.J N x).re-c),abs_nonneg ((W.J N x).re-c)]
    rw [av_add,av_sub,av_const s.pos,av_left,av_add,av_const s.pos] at p
    linarith
  · have hu := (scale_bounds hr sm (show 0 < 40000 by decide)
      (show 40000 < 10^8 by decide) large).1
    have t := av_mono (N := L) (fun x _ => loss_bound W hr sm u.pos hu (u.short hr sm) x)
    rw [av_add,av_add,av_const s.pos] at t
    linarith
  rw [mean_eq]
  linarith

theorem stable_axes {W : Plane} {N : ℕ} {r : ℝ} (t : Tests W N r) :
    let c := W.mean 1 1 N N
    let L := shrink N r 1000
    let T := shrink N r 20000
    StableAxis W L T r c ∧ StableAxis W.dual T L r c := by
  intro c L T
  have l := axisScale t 1000 (by decide) (by decide)
  have u := axisScale t 20000 (by decide) (by decide)
  have ml : L ∈ lengths N r := by simp [L,lengths]
  have mt : T ∈ lengths N r := by simp [T,lengths]
  have mv : shrink N r 40000 ∈ lengths N r := by simp [lengths]
  refine ⟨axis_control t.pos t.small t.large l u t.flatJ rfl (t.stable _ ml _ mt)
    (t.stable _ ml _ mv),axis_control t.pos t.small t.large u l t.flatH ?_ ?_ ?_⟩
  · exact (mean_swap W 1 1 N N).symm
  · rw [← mean_swap W]
    exact t.stable _ ml _ mt
  rw [← mean_swap W]
  exact t.stable _ mv _ mt
#print axioms stable_axes
end Folk
