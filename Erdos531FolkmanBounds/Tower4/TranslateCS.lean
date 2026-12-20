module

public import Erdos531FolkmanBounds.Tower4.Distinct

/-! REPORT7 §7 line 357. One Cauchy–Schwarz step along an additive
direction, retaining the exact normalized difference average. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {X Y : Type}

theorem avg_square {s : Finset X} (hs : s.Nonempty) (f : X → ℝ) :
    (avg s f)^2 ≤ avg s (fun x => f x ^ 2) := by
  have a := avg_mono (s := s) (f := fun _ => (0:ℝ))
    (g := fun i => f i ^ 2 + avg s f ^ 2 - 2*avg s f*f i)
    (fun i _ => by nlinarith [sq_nonneg (f i-avg s f)])
  rw [avg_const hs,avg_sub,avg_add,avg_const hs,avg_mul] at a
  linarith

theorem avg_pow_two {s : Finset X} (hs : s.Nonempty) (f : X → ℝ) (n : ℕ) :
    (avg s f)^(2^n) ≤ avg s (fun x => f x ^ (2^n)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) (avg_square hs _) _).trans
    simpa only [pow_mul] using ih (fun x => f x ^ 2)

variable [Fintype X] [AddCommGroup X] [Fintype Y] [AddCommGroup Y]
theorem avg_translate (f : X → ℝ) (v : X) :
    avg univ (fun x => f (x+v)) = avg univ f := by
  unfold avg
  exact congrArg (fun a : ℝ => a / Fintype.card X) (Equiv.sum_comp (Equiv.addRight v) f)

theorem avg_smear (f : X → ℝ) (v : Y →+ X) :
    avg univ (fun x => avg univ (fun y => f (x+v y))) = avg univ f := by
  rw [avg_swap]
  simp only [avg_translate,avg_const univ_nonempty]

theorem avg_correlation (v : Y →+ X) (f : X → ℝ) :
    avg univ (fun x => (avg univ (fun y => f (x+v y)))^2) =
      avg univ (fun t => avg univ (fun x => f x * f (x+v t))) := by
  have e (x : X) : (avg univ (fun y => f (x+v y)))^2 =
      avg univ (fun y => avg univ (fun t => f (x+v y)*f (x+v y+v t))) := by
    have a (y : Y) : avg univ (fun t => f (x+v y+v t)) = avg univ (fun t => f (x+v t)) := by
      simp only [add_assoc,← map_add]
      exact congrArg (fun a : ℝ => a / Fintype.card Y)
        (Equiv.sum_comp (Equiv.addLeft y) (fun t => f (x+v t)))
    simp only [avg_mul,a]
    rw [sq]
    have b (y : Y) : f (x+v y)*avg univ (fun t => f (x+v t)) =
        avg univ (fun t => f (x+v t))*f (x+v y) := mul_comm _ _
    simp only [b,avg_mul]
  simp only [e]
  rw [avg_smear (fun x => avg univ (fun t => f x * f (x+v t))) v,avg_swap]

theorem cs_step (v : Y →+ X) (f g : X → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (inv : ∀ x y, g (x+v y) = g x) :
    (avg univ (fun x => f x * g x))^2 ≤
      avg univ (fun t => avg univ (fun x => f x * f (x+v t))) := by
  rw [← avg_smear (fun x => f x*g x) v,← avg_correlation]
  apply (avg_square univ_nonempty _).trans
  apply avg_mono
  intro x _
  simp only [inv,mul_comm _ (g x),avg_mul,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hg x)])
#print axioms cs_step
end Folk
