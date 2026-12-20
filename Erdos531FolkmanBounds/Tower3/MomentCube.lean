module

public import Erdos531FolkmanBounds.Tower3.MomentBound

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


variable {L m k H : ℕ} [NeZero L] {f : ZMod L → ℝ}

def Colour (f : ZMod L → ℝ) := ∀ z, 0 ≤ f z ∧ f z ≤ 1

def W (f : ZMod L → ℝ) (x : Tup m) :=
  faceMean f (fun i => (x i : ZMod L))

def mulTuple (a : ℤ) (x : Tup m) : Tup m := fun i => a*x i

def raw (f : ZMod L → ℝ) (m : ℕ) (a : ℤ) (H p : ℕ) :=
  vecAv H (fun x : Tup m => (W f (mulTuple a x))^p)

theorem Colour.bound (h : Colour f) (z : ZMod L) : |f z| ≤ 1 := by
  rw [abs_of_nonneg (h z).1]; exact (h z).2

theorem Colour.vertices (h : Colour f) (x : Dirs m L) : Colour (Folk.vertices f x) := by
  intro z
  exact ⟨prod_nonneg (fun i _ => (h _).1),
    (le_abs_self _).trans (vertices_bound h.bound x z)⟩

theorem Colour.mean (h : Colour f) : 0 ≤ cycMean f ∧ cycMean f ≤ 1 := by
  rw [cyc_eq]
  exact ⟨le_avg univ_nonempty (fun i _ => (h i).1),avg_le univ_nonempty (fun i _ => (h i).2)⟩

theorem Colour.range (h : Colour f) (x : Tup m) : 0 ≤ W f x ∧ W f x ≤ 1 :=
  (h.vertices _).mean

theorem adm_pow {g : ℤ → ℂ} (h : admissible g) (p : ℕ) :
    admissible (fun t => g t ^ p) := by
  induction p with
  | zero => simpa only [pow_zero] using admissible.one
  | succ p ih => simp only [pow_succ]; exact ih.mul h

theorem power_pd (h : Colour f) (a : ℤ) (p : ℕ) :
    SlotPD (fun x : Tup m => ((W f (mulTuple a x) ^ p : ℝ) : ℂ)) := by
  intro x i
  have eq (t : ℤ) : mulTuple a (Function.update x i t) =
      Function.update (mulTuple a x) i (a*t) := by
    funext j
    by_cases e : j = i <;> simp [mulTuple,e]
  simp only [eq,Complex.ofReal_pow]
  exact adm_pow ((cubeLine_pd h.bound _ i).dilate a) p

def parent (h : Colour f) (m : ℕ) (a : ℤ) (p : ℕ) : Parent m where
  f x := ↑(W f (mulTuple a x) ^ p)
  pd := power_pd h a p
  real x := ⟨pow_nonneg (h.range _).1 _,pow_le_one₀ (h.range _).1 (h.range _).2,rfl⟩

theorem mul_scale (a : ℤ) (q : ℕ) (x : Tup m) :
    mulTuple a (scale q x) = mulTuple (a*q) x := by
  ext; simp [mulTuple,scale,stretch,mul_assoc]

theorem M (hk : 2 ≤ k) (mk : m ≤ k) (h : Colour f) (a : ℤ) (p : ℕ)
    (large : 2^(B k (Z₀ k) ^ 2) ≤ H) :
    ∃ q T : ℕ, 0 < q ∧ 0 < T ∧ (q:ℝ)*T ≤ Align.tol (Z₀ k)*H ∧ H ≤ T^(B k (Z₀ k)) ∧
      raw f m a H (2*p) ≤ (raw f m (a*q) T p)^2 + Align.tol (Z₀ k) := by
  obtain ⟨q,T,qp,tp,fit,lb,e⟩ := contraction hk (by unfold Z₀; positivity) mk large
    (parent h m a p)
  refine ⟨q,T,qp,tp,fit,lb,?_⟩
  rw [mul_comm 2]
  simpa only [Parent.sqMean,Parent.mean,parent,Complex.ofReal_re,mul_scale,raw,pow_mul] using e

#print axioms Colour.bound
#print axioms Colour.vertices
#print axioms Colour.mean
#print axioms Colour.range
#print axioms adm_pow
#print axioms power_pd
#print axioms mul_scale
#print axioms M
end Folk.Moment
