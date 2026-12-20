module

public import Erdos531FolkmanBounds.Tower3.AlignPair

/-! End of the induction step. Coverage is tested at the actual point, while
the slope hypotheses can still use both earlier windows. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align
variable {k m H B D J P : ℕ} {ι α β : Type} {τ δ ε ρ : ℝ}

namespace Pair
variable {F : ι → Test k (m+1)} {A : Frame.Pieces ι m}
    {U : α → Test k m} {G : Tests k m H B β} {C : Tup (m+1) → Prop}

def Sufficient (F : ι → Test k (m+1)) (A : Frame.Pieces ι m)
    (U : α → Test k m) (G : Tests k m H B β) (C : Tup (m+1) → Prop)
    (τ δ ε : ℝ) :=
  ∀ (p : Pair k m H B) (d i : ℤ) (n : Tup m),
    i ∈ box (p.atD d).V → prior U G ε p n → C ((p.atD d).z i n) →
    (p.atD d).Ready F A H τ δ i n

theorem readiness (ok : Sufficient F A U G C τ δ ε) (p : Pair k m H B) (d : ℤ) :
    (vecAv (p.atD d).L fun n => av (p.atD d).V fun i =>
      flag (¬(p.atD d).Ready F A H τ δ i n)) ≤
    (vecAv p.h.T fun n => flag (¬prior U G ε p n)) +
      (p.atD d).before (fun z => flag (¬ C z)) := by
  let e := p.atD d
  change (vecAv e.L fun n => av e.V fun i => flag (¬e.Ready F A H τ δ i n)) ≤
    (vecAv e.L fun n => flag (¬prior U G ε p n)) +
      vecAv e.L fun n => av e.V fun i => flag (¬C (e.z i n))
  rw [← vec_add]
  apply vec_mono
  intro n
  rw [← av_const e.horiz (flag (¬prior U G ε p n)),← av_add]
  exact av_mono fun i hi => flag_split fun ha hb =>
    not_not.mpr (ok p d i n hi (not_not.mp ha) (not_not.mp hb))

theorem assemble {E : Expect (Pair k m H B)} (out : Two U G ε E)
    (hh : 0 < H) (cost : ∀ p : Pair k m H B, 2*(p.grid.q : ℝ)*p.grid.T.sqrt.sqrt/H ≤ ε)
    (ok : Sufficient F A U G C τ δ ε)
    (coverage : (vecAv H fun z => flag (¬C z)) ≤ ρ)
    (third : ∀ (p : Pair k m H B) d, (p.atD d).Third F A H D J P τ δ ε)
    (margin : ρ + P / (J+1 : ℝ) + 9*ε ≤ τ) :
    ∃ M, Output F τ H D M := by
  have a : 0 ≤ ρ := le_trans (by
    apply le_trans (vec_const (m+1) hh (0:ℝ)).symm.le
    apply vec_mono
    intro z
    unfold flag
    split <;> simp) coverage
  have b : 0 ≤ ε := by
    have nn : (0:ℝ) ≤ E (fun p => vecAv p.h.T fun n => flag (¬prior U G ε p n)) := by
      have z := out.draw.const 0
      apply le_trans z.symm.le
      have t (p : Pair k m H B) :
          (0:ℝ) ≤ (vecAv p.h.T fun n => flag (¬prior U G ε p n)) + 0 := by
        rw [add_zero]
        apply le_trans (vec_const m p.h.len (0:ℝ)).symm.le
        exact vec_mono fun n => by unfold flag; split <;> simp
      exact (out.draw.loss t).trans_eq (add_zero _)
    linarith only [nn,out.failure]
  unfold Frame.Third at third
  choose M hM using third
  let K (p : Pair k m H B) : Expect (Grid k (m+1) H D) := fun f => av H fun d => M p d f
  refine ⟨fun f => E fun p => K p f, out.draw.bind (K := K)
    (fun p => Draw.scalar hh (fun d => (hM p d).1)),?_,?_⟩
  · intro f hf
    have t (p : Pair k m H B) : K p (fun w => w.mean f) ≤
        (av H fun d => (p.atD d).before f) + 2*ε :=
      av_loss hh fun d => (hM p d).2.1 f hf
    apply (out.draw.loss t).trans
    have nn : 0 ≤ (P:ℝ)/(J+1) := by positivity
    linarith only [a,b,nn,margin,out.provisional hh cost hf]
  · let old (p : Pair k m H B) := vecAv p.h.T fun n => flag (¬prior U G ε p n)
    let unc (p : Pair k m H B) := av H fun d => (p.atD d).before fun z => flag (¬C z)
    have t (p : Pair k m H B) :
        K p (fun g => g.mean fun z => flag (¬Good F τ g z)) ≤
          (old p + unc p) + ((P : ℝ)/(J+1) + 3*ε) := by
      have h (d : ℤ) : M p d (fun g => g.mean fun z => flag (¬Good F τ g z)) ≤
          (p.atD d).before (fun z => flag (¬C z)) + (old p + ((P : ℝ)/(J+1) + 3*ε)) := by
        have r := readiness ok p d
        unfold old
        linarith only [r,(hM p d).2.2]
      apply (av_loss hh h).trans
      unfold unc
      exact le_of_eq (by ring)
    have v : E unc ≤ ρ + 3*ε :=
      (out.provisional hh cost (f := fun z => flag (¬C z))
        (fun _ => flag_unit _)).trans (add_le_add_left coverage _)
    have w : E old ≤ 3*ε := out.failure
    have r := out.draw.loss t
    rw [out.draw.add] at r
    linarith only [v,w,r,margin]

#print axioms readiness
#print axioms assemble
end Pair
end Folk.Align
