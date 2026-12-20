module

public import Erdos531FolkmanBounds.Tower4.TriangularUniform

/-! REPORT7 §6 line 292. A local large cube average from Lemma 1. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {P n k M q : ℕ} [NeZero P]

theorem SlotPD.real_avg {f : Tup n → ℂ} (h : SlotPD f) (hn : 1 ≤ n) (M : ℕ) :
    0 ≤ (vecAv M f).re ∧ ((vecAv M f).re : ℂ) = vecAv M f := by
  cases n with
  | zero => omega
  | succ n =>
    rw [vec_join,vec_swap,← vec_re]
    have e (x : Tup n) := (h.nonempty x).realMean M
    constructor
    · exact sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => D_nn _ _) (e x).1
    simp only [vecAv,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.real_smul,show ∀ x, (↑(av M (fun t => f (join t x))).re : ℂ) =
        av M (fun t => f (join t x)) from fun x => (e x).2.2]

def shortCube (f : ZMod P → ℝ) (n q M : ℕ) :=
  vecAv M fun x : Tup n => faceMean f (fun i => (q:ZMod P)*(x i:ZMod P))

theorem shortCube_eq (f : ZMod P → ℝ) (n q M : ℕ) :
    shortCube f n q M =
      (vecAv M (fun x => cubeLine f (stretch (fun _ : Fin n => 1) q x))).re := by
  rw [← vec_re]
  simp [shortCube,cubeLine,stretch]

theorem large_short {η u : ℝ} (hn : 1 ≤ n) (nk : n ≤ k) (hp : 1 ≤ q) (hm : 0 < M)
    (f : ZMod P → ℝ) (hf : ∀ z, |f z| ≤ 1)
    (he : 0 < η) (small : (2*k+1)*η ≤ u/2) (hu : 0 < u) (unit : u ≤ 1)
    (fit : (q:ℝ)^k*M ≤ η*P) (upper : (cubeInput hn nk f hf).var q M ≤ η)
    (big : u ≤ uniformU (n+1) f) : u/2 ≤ shortCube f n q M := by
  let w := fun _ : Fin n => 1
  let g (x : Tup n) := cubeLine f (stretch w q x)
  have pd : SlotPD (cubeLine (n := n) f) := cubeLine_pd hf
  have mv := vec_change (NeZero.pos P) hm hp he.le fit (pd.real true) w (fun _ => hn.trans nk)
  change vecAv P (fun x : Tup n => ‖cubeLine f x‖^2) ≤
    vecAv M (fun x => ‖g x‖^2) + n*(2*η) at mv
  rw [second_identity] at mv
  change vecAv M (fun x => ‖g x‖^2) - ‖vecAv M g‖^2 ≤ η at upper
  have t := (pd.stretching w q).real_avg hn M
  change 0 ≤ (vecAv M g).re ∧ ((vecAv M g).re : ℂ) = vecAv M g at t
  have sq : ‖vecAv M g‖^2 = (vecAv M g).re^2 := by
    conv => lhs; rw [← t.2,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [shortCube_eq]
  change u/2 ≤ (vecAv M g).re
  apply le_of_sq_le_sq _ t.1
  rw [sq] at upper
  have w := mul_le_mul_of_nonneg_right (by exact_mod_cast nk : (n:ℝ) ≤ k) he.le
  nlinarith

theorem short_from_flat {η u : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) (nk : n ≤ k)
    (f : ZMod P → ℝ) (hf : ∀ z, |f z| ≤ 1) (he : 0 < η) (tiny : η ≤ 1/2^20)
    (small : (2*k+1)*η ≤ u/2) (hu : 0 < u) (unit : u ≤ 1)
    (len : cost k n 1 η ^ 2 ≤ Real.logb 2 P) (big : u ≤ uniformU (n+1) f) :
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧ (P:ℝ) ≤ (M:ℝ)^cost k n 1 η ∧
      (q:ℝ)*M ≤ η*P ∧ u/2 ≤ shortCube f n q M := by
  obtain ⟨q,M,hq,hm,a,b,c⟩ := lemma1 k n hk hn nk 1 P η
    (fun _ => cubeInput hn nk f hf) le_rfl he tiny len
  refine ⟨q,M,hq,hm,a,?_,large_short hn nk hq hm f hf he small hu unit b (c 0) big⟩
  simpa only [pow_one] using fit_pow hq b (hn.trans nk)
#print axioms short_from_flat
end Folk
