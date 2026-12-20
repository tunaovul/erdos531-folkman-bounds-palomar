module

public import Erdos531FolkmanBounds.Tower3.AlignSelect

/-! Separate the two Fourier arguments needed on a retained piece. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m s W H X₀ : ℕ}

def rate (X₀ : ℕ) := 1 / (2 * (X₀:ℝ))

def twice (A : Finset Vertex) : Set Vertex :=
  {v | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, v = (a-b)+(c-d)}

theorem diff_twice {A : Finset Vertex} {v w : Vertex} (hv : v ∈ A) (hw : w ∈ A) :
    v-w ∈ twice A := ⟨v,hv,w,hw,v,hv,v,hv,by simp⟩

namespace Slice
variable (S : Slice) (hh : 0 < H)

def horLaw := ((columnLaw S.parent hh).push colFreq).push fun θ => S.c • θ
def vertLaw (t : ℤ) := blockLaw S.base (N := 4*H) (Nat.mul_pos (by decide) hh) 47 t

def Horizontal (X₀ : ℕ) (P : Law Vertex) :=
  ∀ h : ℕ, h ≤ H →
    (∀ α, broad (S.horLaw hh) H (spread X₀) α → ‖h • α‖ ≤ 1/100) →
      ∃ z, ((h:ℤ),z) ∈ twice P.supp

def Vertical (X₀ : ℕ) (P : Law Vertex) :=
  ∀ v ∈ twice P.supp, ∀ w ∈ twice P.supp, ∀ u ∈ twice P.supp,
    broad (S.vertLaw hh (v+w-u).1) H (spread X₀) (v+w-u).2

theorem certificate {P : Law Vertex} (lift : S.Horizontal hh X₀ P)
    (detect : S.Vertical hh X₀ P) :
    Certificate (↑P.supp) (twice P.supp) H (spread X₀) (S.horLaw hh) (S.vertLaw hh) := by
  refine ⟨fun _ hv _ hw => diff_twice hv hw,lift,?_,?_⟩
  · intro v hv
    have t := detect v hv v hv v hv
    rw [add_sub_cancel_right] at t
    exact t
  · intro v hv w hw u hu e
    have t := detect v hv w hw u hu
    rw [Prod.fst_sub,Prod.fst_add,e,sub_self,Prod.snd_sub,Prod.snd_add] at t
    exact t

theorem cover (big : 2^30 ≤ X₀) :
    ∃ A : Family, A.card ≤ X₀^4 ∧
      (av H fun i => residual (S.μ i) H (outside A i)) ≤ tol X₀ ∧
      ∀ B ∈ A, ∃ P, S.Retained hh (rate X₀) P ∧ B = (↑P.supp : Set Vertex) := by
  have hx : (2:ℝ)^30 ≤ X₀ := by exact_mod_cast big
  have xp : (0:ℝ) < X₀ := by linarith
  have hr : 0 < rate X₀ := by unfold rate; positivity
  have sm : rate X₀ ≤ 1/2^30 := one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨A,n,kept,stop⟩ := S.iterate hh hr sm (X₀^4)
  refine ⟨A,n,?_,kept⟩
  rw [← S.residual_eq hh]
  rcases stop with h|h
  · exact h.trans_eq (by unfold rate tol; field_simp)
  · have u := (le_add_of_nonneg_left ((S.law hh).mass_nn (remaining A))).trans h
    rw [Nat.cast_pow,rate] at u
    field_simp at u
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (X₀:ℝ))]

end Slice

def Detection : Prop :=
  ∀ (S : Slice) {H X₀ : ℕ} (hh : 0 < H), 2^30 ≤ X₀ →
    ∀ P, S.Retained hh (rate X₀) P → S.Horizontal hh X₀ P ∧ S.Vertical hh X₀ P

theorem rows_of_detection (d : Detection) : Rows k m := by
  intro s W H a F y
  have big : 2^30 ≤ X k s W :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by have := a.hk; nlinarith : 30 ≤ 100*k^2)).trans a.prefactor
  obtain ⟨A,n,low,kept⟩ := (F.slice y).cover a.big big
  refine ⟨A,n,low,?_⟩
  intro B hB
  obtain ⟨P,ret,rfl⟩ := kept B hB
  obtain ⟨lift,detect⟩ := d (F.slice y) a.big big P ret
  exact ⟨twice P.supp,(F.slice y).certificate a.big lift detect⟩

theorem alignment_of_detection (base : Alignment k 0) (d : Detection) : Alignment k m :=
  alignment_of_rows base (fun _ => rows_of_detection d)

open Slice
#print axioms diff_twice
#print axioms certificate
#print axioms cover
#print axioms rows_of_detection
#print axioms alignment_of_detection
end Folk.Align
