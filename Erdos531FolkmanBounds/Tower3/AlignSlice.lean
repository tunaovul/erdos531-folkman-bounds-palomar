module

public import Erdos531FolkmanBounds.Tower3.AlignReduction

/-! (6). Push the submeasure into the parent coordinates before applying
positive definiteness. Translation cancels on differences, even if the
translation is not a multiple of the dilation. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H k m : ℕ}

structure Slice where
  parent : Plane
  c : ℕ
  l : ℤ
  μ : ℤ → Law Tor
  spec : ∀ x, spectrum (μ x) (parent.W (l + (c:ℤ)*x))

def Test.slice (F : Test k (m+1)) (y : Tup m) : Slice where
  parent := F.raw (affine F.tail F.c y)
  c := F.c
  l := F.shift 0
  μ i := F.μ (join i y)
  spec i := by
    have eq : affine F.shift F.c (join i y) =
        join (F.shift 0 + (F.c:ℤ)*i) (affine F.tail F.c y) := by
      funext j
      cases j using Fin.cases <;> simp [affine,Test.tail]
    have h := F.spec (join i y)
    rw [eq] at h
    exact h

namespace Slice
variable (S : Slice)

def base : Plane where
  W x := S.parent.W ((S.c:ℤ)*x)
  μ x := S.parent.μ ((S.c:ℤ)*x)
  rows _ := S.parent.rows _
  rowPeriod _ := S.parent.rowPeriod _
  cols t := (S.parent.cols t).dilate _
  bounded _ := S.parent.bounded _

def toParent (v : Vertex) : Vertex := (S.l + (S.c:ℤ)*v.1,v.2)
def J (H : ℕ) (v : Vertex) : ℝ := smooth (S.μ v.1) H v.2
def law (hh : 0 < H) : Law Vertex :=
  ((triangleLaw hh).bindPairs S.μ).push (fun z => (z.1,z.2))

theorem integral (hh : 0 < H) (f : Vertex → ℝ) :
    (S.law hh).ev f = av H fun i => (S.μ i).ev fun z => f (i,z) := by
  rw [law,Law.push_ev]
  simp only [Law.ev,Law.bindPairs,triangleLaw,sum_sigma,av,smul_eq_mul,mul_sum,mul_assoc]

theorem parent_J (H : ℕ) (v : Vertex) : S.J H v = S.parent.B H (S.toParent v) := by
  have h := (S.spec v.1).modMean_eq H v.2
  simp only [modMean,smul_neg] at h
  simp only [J,Plane.B,toParent,h,Complex.ofReal_re]

theorem parent_diff (H : ℕ) (v w : Vertex) :
    S.parent.B H (S.toParent v - S.toParent w) = S.base.B H (v-w) := by
  simp only [Plane.B,toParent,base,Prod.fst_sub,Prod.snd_sub,add_sub_add_left_eq_sub,mul_sub]

theorem psd (hh : 0 < H) (M : Law Vertex) :
    (M.ev (S.J H))^2 ≤ M.ev fun v => M.ev fun w => S.base.B H (v-w) := by
  have h := B_psd S.parent hh (M.push S.toParent)
  simp only [Law.push_ev,S.parent_diff,← S.parent_J] at h
  exact h

theorem residual_eq (hh : 0 < H) (A : Family) :
    ((S.law hh).cut (fun v => outside A v.1 v.2)).ev (S.J H) =
      av H (fun i => residual (S.μ i) H (outside A i)) := by
  rw [Law.cut_ev,integral]
  rfl

theorem pairs (hh : 0 < H) {r : ℝ} (hr : 0 < r) (p : Vertex → Prop)
    (high : 2*r ≤ ((S.law hh).cut p).ev (S.J H)) :
    4*r^2 ≤ (S.law hh).ev fun v => (star S.base hh (S.law hh) v).mass p := by
  simp_rw [star_mass]
  rw [Law.ev_comm]
  have b := (pow_le_pow_left₀ (by positivity) high 2).trans (S.psd hh _)
  rw [show 4*r^2 = (2*r)^2 by ring]
  exact b.trans (Law.ev_mono _ fun z _ => Law.cut_le _ _ (fun w => S.base.B_nn _ (z-w)))

#print axioms integral
#print axioms parent_J
#print axioms parent_diff
#print axioms psd
#print axioms residual_eq
#print axioms pairs
end Slice
end Folk.Align
