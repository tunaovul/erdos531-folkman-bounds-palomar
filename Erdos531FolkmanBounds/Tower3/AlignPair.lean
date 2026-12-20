module

public import Erdos531FolkmanBounds.Tower3.AlignGrid

/-! First and second calls. Retain both windows to reconstruct n₀ from
the new index n₁. Only the combined grid is needed for the point marginal. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align
variable {k m H B D J P : ℕ} {ι α β : Type} {τ δ ε ρ : ℝ}

structure Pair (k m H B : ℕ) where
  g : Grid k m H B
  h : Grid k m g.T B

namespace Pair

def grid (p : Pair k m H B) := p.g.chain p.h

abbrev Tests (k m H B : ℕ) (β : Type) := Grid k m H B → β → Test k m

def prior (F : α → Test k m) (G : Tests k m H B β) (ε : ℝ)
    (p : Pair k m H B) (n : Tup m) :=
  Good F ε p.g (p.g.atIndex (p.h.atIndex n)) ∧ Good (G p.g) ε p.h (p.h.atIndex n)

structure Two (F : α → Test k m) (G : Tests k m H B β) (ε : ℝ)
    (E : Expect (Pair k m H B)) : Prop where
  draw : Draw E
  marginal : Close (fun f => E fun p => p.grid.mean f) (vecAv H) (2*ε)
  failure : E (fun p => vecAv p.h.T fun n => flag (¬ prior F G ε p n)) ≤ 3*ε

variable {F : α → Test k m} {G : Tests k m H B β}

theorem first_fixed (g : Grid k m H B) {E : Expect (Grid k m g.T B)}
    (out : Output (G g) ε g.T B E) :
    E (fun h => vecAv h.T fun n => flag (¬ prior F G ε ⟨g,h⟩ n)) ≤
      g.mean (fun z => flag (¬ Good F ε g z)) + 2*ε := by
  let lost (n : Tup m) := flag (¬ Good F ε g (g.atIndex n))
  let now (h : Grid k m g.T B) (n : Tup m) := flag (¬Good (G g) ε h n)
  have t (h : Grid k m g.T B) :
      (vecAv h.T fun n => flag (¬ prior F G ε ⟨g,h⟩ n)) ≤
        h.mean lost + h.mean (now h) + 0 := by
    rw [add_zero,Grid.mean,Grid.mean,← vec_add]
    exact vec_mono fun n => flag_split fun a b =>
      not_not.mpr ⟨not_not.mp a,not_not.mp b⟩
  have u := out.draw.loss t
  rw [out.draw.add,add_zero] at u
  have v : E (fun h => h.mean lost) ≤ vecAv g.T lost + ε :=
    out.marginal lost (fun _ => flag_unit _)
  have w : E (fun h => h.mean (now h)) ≤ ε := out.failure
  change _ ≤ vecAv g.T lost + _
  linarith only [u,v,w]

theorem two {M : Expect (Grid k m H B)} (one : Output F ε H B M)
    (second : ∀ g, ∃ E, Output (G g) ε g.T B E) :
    ∃ E, Two F G ε E := by
  choose N out using second
  let E : Expect (Pair k m H B) := fun f => M fun g => N g fun h => f (Pair.mk g h)
  refine ⟨E,?_,?_,?_⟩
  · exact one.draw.bind (K := fun g f => N g fun h => f (Pair.mk g h))
      fun g => (out g).draw.bind (K := fun h f => f (Pair.mk g h)) fun _ => Draw.point _
  · intro f hf
    have step (g : Grid k m H B) :
        N g (fun h => (g.chain h).mean f) ≤ g.mean f + ε := by
      simp only [Grid.mean,Grid.chain_at]
      exact (out g).marginal (fun n => f (g.atIndex n)) (fun _ => hf _)
    have t := one.draw.loss step
    have u : M (fun g => g.mean f) ≤ vecAv H f + ε := one.marginal f hf
    apply t.trans
    linarith only [u]
  · apply (one.draw.loss (fun g => first_fixed (F := F) g (out g))).trans
    linarith only [one.failure]

def atD (p : Pair k m H B) (d : ℤ) := p.grid.frame d

theorem provisional (p : Pair k m H B) (hh : 0 < H)
    (cost : 2*(p.grid.q : ℝ)*p.grid.T.sqrt.sqrt/H ≤ ε)
    {f : Tup (m+1) → ℝ} (hf : UnitTest f) :
    (av H fun d => (p.atD d).before f) ≤
      p.grid.mean (fun y => av H fun x => f (join x y)) + ε := by
  change (av H fun d => vecAv p.grid.T fun n => av p.grid.T.sqrt.sqrt fun i =>
    f (join (d + (p.grid.q : ℤ)*i) (p.grid.atIndex n))) ≤ _
  rw [vec_swap]
  apply vec_loss p.grid.len
  intro n
  rw [av_swap]
  apply le_trans _ (av_const (p.atD 0).horiz _).le
  apply av_mono
  intro i hi
  apply (shift_box hh (f := fun d => f (join d (p.grid.atIndex n)))
    (fun _ => hf _) hi p.grid.q).trans
  exact add_le_add_right cost _

theorem Two.provisional {E : Expect (Pair k m H B)} (out : Two F G ε E)
    (hh : 0 < H) (cost : ∀ p : Pair k m H B, 2*(p.grid.q : ℝ)*p.grid.T.sqrt.sqrt/H ≤ ε)
    {f : Tup (m+1) → ℝ} (hf : UnitTest f) :
    E (fun p => av H fun d => (p.atD d).before f) ≤ vecAv H f + 3*ε := by
  let r (y : Tup m) := av H fun x => f (join x y)
  have v : E (fun p => p.grid.mean r) ≤ vecAv H r + 2*ε :=
    out.marginal r (fun _ => av_unit hh fun _ => hf _)
  apply (out.draw.loss fun p => Pair.provisional p hh (cost p) hf).trans
  rw [vec_join,vec_swap]
  change _ ≤ vecAv H r + _
  linarith only [v]

#print axioms first_fixed
#print axioms two
#print axioms provisional
#print axioms Two.provisional
end Pair
end Folk.Align
