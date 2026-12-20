module

public import Erdos531FolkmanBounds.Tower4.RootStep

/-! REPORT7 §5.1. Reduction of inputs of arity one and common-grid gain. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
namespace Input

variable {k : ℕ} (F : Input k 1)
def ix : Fin F.arity := ⟨0,F.pos⟩
theorem unique (i : Fin F.arity) : i = F.ix := by
  have := F.dim
  apply Fin.ext
  simp [ix]
  omega
def width := F.w F.ix
theorem width_le : F.width ≤ k :=
  (single_le_sum (f := F.w) (fun _ _ => Nat.zero_le _) (mem_univ F.ix)).trans F.budget
def line (q : ℕ) (t : ℤ) := F.W fun _ => (q:ℤ)^F.width*t

theorem line_spectrum (q : ℕ) : ∃ μ, spectrum μ (F.line q) := by
  obtain ⟨μ,h⟩ := (F.pd (fun _ => 0) F.ix).2
  have t := h.dilate (q^F.width)
  have eq (x : ℤ) : Function.update (fun _ => (0:ℤ)) F.ix (((q^F.width:ℕ):ℤ)*x) =
      fun _ => (q:ℤ)^F.width*x := by
    funext i
    rw [F.unique i,Function.update_self,Nat.cast_pow]
  refine ⟨μ.push (fun a => q^F.width • a),?_⟩
  unfold spectrum at t ⊢
  intro x
  simpa only [eq,line] using t x

theorem line_mul (q p : ℕ) : F.line (q*p) = fun t => F.line q ((↑(p^F.width:ℕ):ℤ)*t) := by
  funext t
  simp [line,mul_pow,mul_assoc]

theorem vec_line {V : Type} [AddCommMonoid V] [SMul ℝ V] (M q : ℕ) (g : ℂ → V) :
    vecAv M (fun x => g (F.grid q x)) = av M (fun t => g (F.line q t)) := by
  let e (t : ℤ) : Fin F.arity → ℤ := fun _ => t
  have inj : Function.Injective e := fun _ _ h => congrFun h F.ix
  have eq : Fintype.piFinset (fun _ : Fin F.arity => box M) = (box M).image e := by
    ext x
    rw [Fintype.mem_piFinset,mem_image]
    constructor
    · intro t
      exact ⟨x F.ix,t _,funext fun i => congrArg x (F.unique i).symm⟩
    rintro ⟨j,hj,rfl⟩ i
    exact hj
  rw [vecAv,eq,sum_image inj.injOn,av]
  apply sum_congr rfl
  intro j _
  have h : F.grid q (e j) = F.line q j := by
    unfold grid line
    congr 1
    funext i
    rw [F.unique i]
    rfl
  rw [h,prod_eq_single_of_mem F.ix (mem_univ _)]
  intro i _ m
  exact (m (F.unique i)).elim

theorem var_line (q M : ℕ) : F.var q M = variance M (F.line q) := by
  rw [var,variance,F.vec_line M q (fun z => ‖z‖^2)]
  rw [show vecAv M (F.grid q) = av M (F.line q) from F.vec_line M q id]

def score (q S : ℕ) := (av S (F.line q)).re
theorem score_bounds (q S : ℕ) : 0 ≤ F.score q S ∧ F.score q S ≤ 1 := by
  obtain ⟨μ,h⟩ := F.line_spectrum q
  rw [score,h.average,Complex.ofReal_re]
  exact ⟨μ.ev_nn fun _ _ => K_nn _ _,μ.sum_le zero_le_one (fun _ _ => K_le _ _)⟩

theorem score_change (q : ℕ) {S M p : ℕ} {r : ℝ} (hr : 0 < r) (sm : r ≤ 1/2^30)
    (hs : 0 < S) (hm : 0 < M) (hp : 1 ≤ p) (fit : (p:ℝ)^k*M ≤ r^1000*S) :
    F.score q S ≤ F.score (q*p) M + r^490 := by
  obtain ⟨μ,h⟩ := F.line_spectrum q
  have cp : ((p^F.width:ℕ):ℝ)*M ≤ r^1000*S := by
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by exact_mod_cast hp : (1:ℝ) ≤ p) F.width_le) (Nat.cast_nonneg M)).trans fit
  have b := μ.ev_mono fun a _ => (le_add_of_nonneg_right (penalty_nn _ _)).trans
    (kernel_compare hr sm hs hm cp a)
  rw [Law.ev_add] at b
  rw [score,score,F.line_mul,h.average,(h.dilate _).average,Complex.ofReal_re,Complex.ofReal_re]
  have e : (μ.push fun a => p^F.width • a).ev (K M) =
      μ.ev (fun a => K M (p^F.width • a)) := by
    rw [Law.ev,Law.ev,← sum_fiberwise_of_maps_to (g := fun a : Tor => p^F.width • a)
      (t := μ.supp.image (fun a => p^F.width • a)) (fun a ha => mem_image_of_mem _ ha)]
    apply sum_congr rfl
    intro a _
    change (∑ z ∈ μ.supp with p^F.width • z = a, μ.wt z)*K M a = _
    rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [e]
  exact b.trans (add_le_add le_rfl (μ.ev_const (by positivity)))

theorem score_gain {q S M : ℕ} {b J : ℕ} {η r A : ℝ} (h : Budget k b η r A J)
    (hs : 0 < S) (step : RootStep k S M r) (var : η < F.var q S) :
    ∃ p : ℕ, 1 ≤ p ∧ (p:ℝ)^k*M ≤ r^1000*S ∧
      F.score q S + r^3 ≤ F.score (q*p) M + r^300 := by
  obtain ⟨μ,hf⟩ := F.line_spectrum q
  have hr := h.pos
  have sm := h.small
  have u : r ≤ 1 := by linarith
  rw [var_line] at var
  obtain ⟨a,ha⟩ := find_boost hf hs hr u (h.gap.trans_lt var)
  obtain ⟨p,hp,pb,tiny⟩ := step.approx h.hk (F.wpos F.ix) F.width_le a
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have f : (p:ℝ)^k*M ≤ r^1000*S :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast pb : (p:ℝ) ≤ searchBound k M) k) (Nat.cast_nonneg _)).trans step.fits
  have cp : ((p^F.width:ℕ):ℝ)*M ≤ r^1000*S := by
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p1 F.width_le)
      (Nat.cast_nonneg M)).trans f
  refine ⟨p,hp,f,?_⟩
  rw [score,score,line_mul]
  exact one_gain hf hr sm hs step.pos cp ha
    (tiny.trans (pow_le_pow_of_le_one hr.le u (by decide)))
#print axioms score_gain
end Input
end Folk
