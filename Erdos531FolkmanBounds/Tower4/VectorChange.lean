module

public import Erdos531FolkmanBounds.Tower4.Tensorize

/-! REPORT7 §§2,5.2. Telescoping changes in a product average. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {n k N M p : ℕ} {s : ℝ}
def SlotPD (f : Tup n → ℂ) :=
  ∀ x i, admissible (fun t => f (Function.update x i t))

def SlotReal (f : Tup n → ℝ) :=
  ∀ x i, ∃ g : ℤ → ℂ, admissible g ∧ ∀ t, f (Function.update x i t) = (g t).re

def stretch (w : Fin n → ℕ) (q : ℕ) (x : Tup n) : Tup n :=
  fun i => (q:ℤ)^w i * x i

@[simp] theorem stretch_one (w : Fin n → ℕ) (x : Tup n) : stretch w 1 x = x := by
  ext; simp [stretch]
theorem stretch_mul (w : Fin n → ℕ) (q p : ℕ) (x : Tup n) :
    stretch w (q*p) x = stretch w q (stretch w p x) := by
  ext; simp [stretch,mul_pow,mul_assoc]
theorem stretch_update (w : Fin n → ℕ) (q : ℕ) (x : Tup n) (i : Fin n) (t : ℤ) :
    stretch w q (Function.update x i t) =
    Function.update (stretch w q x) i ((q:ℤ)^w i*t) := by
  funext j
  by_cases h : j = i
  · simp [stretch,h]
  simp [stretch,Function.update_of_ne h]
theorem SlotPD.stretching {f : Tup n → ℂ} (h : SlotPD f) (w : Fin n → ℕ) (q : ℕ) :
    SlotPD (fun x => f (stretch w q x)) := by
  intro x i
  simp only [stretch_update]
  exact (h _ _).dilate _

theorem SlotPD.real {f : Tup n → ℂ} (h : SlotPD f) (j : Bool) :
    SlotReal (fun x => moment j (f x)) :=
  fun x i => (h x i).moment j

theorem SlotPD.nonempty {f : Tup (n+1) → ℂ} (h : SlotPD f) (x : Tup n) :
    admissible (fun t => f (join t x)) := by
  simpa only [join_update_zero] using h (join 0 x) 0

theorem fit_pow {w : ℕ} (hp : 1 ≤ p) (fit : (p:ℝ)^k*M ≤ s*N) (hw : w ≤ k) :
    ((p^w:ℕ):ℝ)*M ≤ s*N := by
  rw [Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by exact_mod_cast hp : (1:ℝ) ≤ p) hw) (Nat.cast_nonneg _)).trans fit

theorem stretch_join (w : Fin (n+1) → ℕ) (q : ℕ) (t : ℤ) (x : Tup n) :
    stretch w q (join t x) = join ((q:ℤ)^w 0*t) (stretch (fun i => w i.succ) q x) := by
  funext i
  cases i using Fin.cases <;> simp [stretch]

theorem vec_loss {f g : Tup n → ℝ} (hn : 0 < N) (h : ∀ x, f x ≤ g x + s) :
    vecAv N f ≤ vecAv N g + s :=
  (vec_mono h).trans_eq (by rw [vec_add,vec_const _ hn])

theorem av_loss {f g : ℤ → ℝ} (hn : 0 < N) (h : ∀ x, f x ≤ g x + s) :
    av N f ≤ av N g + s :=
  (av_mono (fun x _ => h x)).trans_eq (by rw [av_add,av_const hn])

theorem vec_change (hn : 0 < N) (hm : 0 < M) (hp : 1 ≤ p)
    (hs : 0 ≤ s) (fit : (p:ℝ)^k*M ≤ s*N) {f : Tup n → ℝ} (h : SlotReal f)
    (w : Fin n → ℕ) (hw : ∀ i, w i ≤ k) :
    vecAv N f ≤ vecAv M (fun x => f (stretch w p x)) + n*(2*s) := by
  induction n with
  | zero =>
    rw [vec_zero,vec_zero,Nat.cast_zero,zero_mul,add_zero,Subsingleton.elim
      (stretch w p (fun _ => 0)) (fun _ => 0)]
  | succ n ih =>
    have first (x : Tup n) : av N (fun t => f (join t x)) ≤
        av M (fun t => f (join ((p:ℤ)^w 0*t) x)) + 2*s := by
      obtain ⟨g,hg,e⟩ := h (join 0 x) 0
      simp only [join_update_zero] at e
      simp only [e,av_re]
      simpa only [Nat.cast_pow] using hg.change hn hm hs (fit_pow hp fit (hw 0))
    have rest (t : ℤ) : SlotReal (fun x : Tup n => f (join t x)) := by
      intro x i
      simpa only [join_update_succ] using h (join t x) i.succ
    have a := vec_loss hn first
    rw [← vec_swap N M] at a
    rw [vec_join,vec_swap,vec_join]
    simp only [stretch_join]
    have b := av_loss hm (fun t => ih (rest ((p:ℤ)^w 0*t))
      (fun i => w i.succ) (fun i => hw _))
    rw [Nat.cast_succ]
    linarith
#print axioms vec_change
end Folk
