module

public import Erdos531FolkmanBounds.Tower3.MomentReflection

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


namespace Noise
variable {m L : ℕ} (d : Noise)

def product : (m : ℕ) → Law (Tup m)
  | 0 => ⟨{0},fun _ => 1,fun _ _ => zero_le_one,by simp⟩
  | m+1 => ((product m).bindPairs fun _ => d.μ).push fun z => join z.2 z.1

theorem empty (f : Tup 0 → ℝ) : (d.product 0).ev f = f 0 := by simp [product,Law.ev]

theorem step (f : Tup (m+1) → ℝ) :
    (d.product (m+1)).ev f = (d.product m).ev fun x => d.μ.ev fun t => f (join t x) := by
  rw [product,Law.push_ev]
  simp only [Law.ev,Law.bindPairs,sum_sigma,mul_sum,mul_assoc]

theorem const (m : ℕ) (c : ℝ) : (d.product m).ev (fun _ => c) = c := by
  induction m with
  | zero => rw [empty]
  | succ m ih =>
    have e : d.μ.ev (fun _ => c) = c := by rw [Law.ev,← sum_mul,d.prob,one_mul]
    simp only [step,e,ih]

theorem tri_product {H : ℕ} (hh : 0 < H) (a : ℤ) (f : Tup m → ℝ) :
    ((triangular hh a).product m).ev f = vecAv H (fun x => f (mulTuple a x)) := by
  induction m with
  | zero => rw [empty,vec_zero,Subsingleton.elim (mulTuple a _) 0]
  | succ m ih =>
    have e (t : ℤ) (x : Tup m) : mulTuple a (join t x) = join (a*t) (mulTuple a x) := by
      funext i; cases i using Fin.cases <;> simp [mulTuple]
    rw [step,ih,vec_join,vec_swap]
    simp only [e,tri_mean]

theorem remove {f : Tup m → ℝ} (h : SlotReal f) (v : Tup m) :
    (d.product m).ev (fun x => f (v+x)) ≤ (d.product m).ev f := by
  induction m with
  | zero => rw [empty,empty,Subsingleton.elim (v+0) 0]
  | succ m ih =>
    let y : Tup m := fun i => v i.succ
    have e (t : ℤ) (x : Tup m) : v+join t x = join (v 0+t) (y+x) := by
      funext i; cases i using Fin.cases <;> simp [y]
    rw [step,step]
    simp only [e]
    apply le_trans (b := (d.product m).ev fun x => d.μ.ev fun t => f (join t (y+x)))
    · apply Law.ev_mono
      intro x _
      obtain ⟨g,hg,eq⟩ := h (join 0 (y+x)) 0
      simp only [join_update_zero] at eq
      simp only [eq]
      exact (le_abs_self _).trans (d.maximal hg _)
    rw [Law.ev_comm,Law.ev_comm (d.product m) d.μ (fun x t => f (join t x))]
    apply Law.ev_mono
    intro t _
    apply ih (f := fun x => f (join t x)) _ y
    intro x i
    simpa only [join_update_succ] using h (join t x) i.succ

variable [NeZero L] {f : ZMod L → ℝ}

def central (f : ZMod L → ℝ) (m r : ℕ) :=
  (d.product m).ev fun x => W f x ^ r

theorem R (h : Colour f) (r : ℕ) (v : ℤ) (y : Tup m) :
    ((d.product m).ev fun x => d.μ.ev fun t =>
      (2 * W f (y+x)^2 - W f (join (v+t) (y+x)))^r) ≤ d.central f (m+1) r := by
  apply (Law.ev_mono _ (fun x _ => reflect_face d h r v (y+x))).trans
  rw [central,step,Law.ev_comm,Law.ev_comm (d.product m) d.μ
    (fun x t => W f (join t x)^r)]
  apply Law.ev_mono
  intro t _
  apply d.remove (f := fun x => W f (join t x)^r) _ y
  intro x i
  have a := adm_pow ((cubeLine_pd (n := m+1) h.bound).tail t x i) r
  refine ⟨_,a,fun u => ?_⟩
  simp only [cubeLine,W,← Complex.ofReal_pow,Complex.ofReal_re]

#print axioms empty
#print axioms step
#print axioms const
#print axioms tri_product
#print axioms remove
#print axioms R
end Noise
end Folk.Moment
