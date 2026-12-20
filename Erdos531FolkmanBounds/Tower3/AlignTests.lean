module

public import Erdos531FolkmanBounds.Tower3.AlignStep

/-! Tests for the first two calls. For C use the existing signed 48-factor
block with free slots distributed as D_(4H). This gives a uniform lower
weight on [-2H,2H] with the last slot forced by the horizontal sum. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m H B : ℕ} {ι : Type}

theorem real_mul {z w : ℂ} (a : UnitReal z) (b : UnitReal w) : UnitReal (z*w) := by
  rw [← a.2.2,← b.2.2,← Complex.ofReal_mul]
  exact ⟨mul_nonneg a.1 b.1,(mul_le_of_le_one_right a.1 b.2.1).trans a.2.1,rfl⟩

theorem real_prod {α : Type} (S : Finset α) (f : α → ℂ) (h : ∀ i, UnitReal (f i)) :
    UnitReal (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp [UnitReal]
  | insert i S hi ih =>
    rw [prod_insert hi]
    exact real_mul (h _) ih

theorem real_vec (hh : 0 < H) {f : Tup m → ℂ} (h : ∀ i, UnitReal (f i)) :
    UnitReal (vecAv H f) := by
  have b : vecAv H f = ↑(vecAv H fun i => (f i).re) := by
    simp only [vecAv,Complex.ofReal_sum,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    exact sum_congr rfl fun i _ => by rw [(h i).2.2]
  rw [b]
  exact ⟨(vec_const m hh (0:ℝ)).symm.le.trans (vec_mono fun i => (h i).1),
    (vec_mono fun i => (h i).2.1).trans_eq (vec_const m hh _),rfl⟩

namespace Test
variable (F : Test k (m+1))

/-- Parent in the original horizontal coordinate, before merging characters. -/
def raw (y : Tup m) : Plane where
  W x t := F.P t (join x y)
  μ x := (F.axis (join x y)).2.choose
  rows _ := (F.axis _).2.choose_spec
  rowPeriod _ := (F.axis _).1
  cols t := (F.base t).nonempty y
  bounded _ _ := (F.axis _).bound _

def plane (y : Tup m) : Plane where
  W x := (F.raw y).W ((F.c:ℤ)*x)
  μ x := (F.raw y).μ ((F.c:ℤ)*x)
  rows _ := (F.raw y).rows _
  rowPeriod _ := (F.raw y).rowPeriod _
  cols t := ((F.raw y).cols t).dilate _
  bounded _ := (F.raw y).bounded _

def tail : Tup m := fun i => F.shift i.succ

theorem varies (y : Tup m) (i : Fin m) :
    Varies (fun t => F.plane (Function.update y i t)) := by
  intro x t
  change admissible fun u => F.P t (join ((F.c:ℤ)*x) (Function.update y i u))
  simp only [← join_update_succ]
  exact F.base _ _ _

def horizontal (hh : 0 < H) : Test k m where
  a := 1
  apos := by decide
  budget := by have := F.budget; omega
  c := F.c
  cpos := F.cpos
  shift := F.tail
  P x y := ((F.plane y).R H x : ℂ)
  real x y := by
    refine ⟨av_nn (fun _ _ => sq_nonneg _),?_,rfl⟩
    exact (av_mono (N := H) fun t _ => pow_le_one₀ (norm_nonneg _)
      ((F.plane y).bounded x t) (n := 2)).trans_eq (av_const hh _)
  base x y i := (F.varies y i).R hh x
  axis y := (F.plane y).R_adm hh
  μ z := ((columnLaw (F.raw (affine F.tail F.c z)) hh).push colFreq).push
    fun θ => F.c • θ
  spec z := by
    have h := wave_one (columnLaw (F.raw (affine F.tail F.c z)) hh) colFreq
    rw [R_wave] at h
    exact h.dilate F.c

def block (hh : 0 < H) (u : ℤ) : Test k m where
  a := F.a
  apos := F.apos
  budget := by have := F.budget; omega
  c := F.c
  cpos := F.cpos
  shift := F.tail
  P t y := (F.plane y).C (4*H) 48 u t
  real t y := by
    unfold Plane.C
    apply real_vec (by positivity)
    intro v
    exact real_mul (real_prod _ _ (fun _ => F.real _ _)) (F.real _ _)
  base t y i := (F.varies y i).C (N := 4*H) (by positivity) 48 u t
  axis y := (F.plane y).C_adm (N := 4*H) (by positivity) 48 u
  μ z := blockLaw (F.plane (affine F.tail F.c z)) (N := 4*H) (by positivity) 47 u
  spec z := block_spectrum (F.plane (affine F.tail F.c z)) (N := 4*H) (by positivity) (by decide : 0 < 47) u

def slope (hh : 0 < H) (g : Grid k m H B) : Test k m where
  a := F.a+1
  apos := Nat.succ_pos _
  budget := by have := F.budget; omega
  c := F.c*g.q
  cpos := Nat.mul_pos F.cpos g.step
  shift := affine F.tail F.c g.w
  P t := (F.block hh g.q).P (((g.q^F.a:ℕ):ℤ)*t)
  real _ _ := (F.block hh g.q).real _ _
  base _ := (F.block hh g.q).base _
  axis _ := ((F.block hh g.q).axis _).dilate _
  μ n := ((F.block hh g.q).μ (g.atIndex n)).push fun θ => (g.q^F.a) • θ
  spec n := by
    have h := ((F.block hh g.q).spec (g.atIndex n)).dilate (g.q^F.a)
    have eq : affine (F.block hh g.q).shift (F.block hh g.q).c (g.atIndex n) =
        affine (affine F.tail F.c g.w) (F.c*g.q) n := by
      change affine F.tail F.c _ = _
      funext j
      simp [affine,Grid.atIndex]
      ring
    rw [eq] at h
    exact h

end Test

def initial (F : ι → Test k (m+1)) (hh : 0 < H) (i : ι × Bool) :=
  if i.2 then (F i.1).horizontal hh else (F i.1).block hh 0

def slopes (F : ι → Test k (m+1)) (hh : 0 < H) : Pair.Tests k m H B ι :=
  fun g i => (F i).slope hh g

open Test
#print axioms real_mul
#print axioms real_prod
#print axioms real_vec
#print axioms varies
end Folk.Align
