module

public import Erdos531FolkmanBounds.Tower4.GeneralCS

/-! REPORT7 §7 lines 352–357. Directions for subset sums. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {s k P : ℕ}
def form (I : Finset (Fin s)) (x : Dirs s P) := ∑ i ∈ I, x i

def axis (j : Fin s) : ZMod P →+ Dirs s P where
  toFun t i := if i = j then t else 0
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp; split <;> simp

theorem form_axis (S : Finset (Fin s)) (j : Fin s) (t : ZMod P) :
    form S (axis j t) = if j ∈ S then t else 0 := by simp [form,axis]

theorem form_add (S : Finset (Fin s)) (x y : Dirs s P) :
    form S (x+y) = form S x + form S y := by simp [form,sum_add_distrib]

theorem form_sub (S : Finset (Fin s)) (x y : Dirs s P) :
    form S (x-y) = form S x - form S y := by simp [form,sum_sub_distrib]

def direction (I : Finset (Fin s)) (i j : Fin s) : ZMod P →+ Dirs s P :=
  if j ∈ I then axis j else axis i - axis j

theorem direction_hit {I : Finset (Fin s)} {i : Fin s} (hi : i ∈ I)
    (j : Fin s) (t : ZMod P) : form I (direction I i j t) = t := by
  by_cases a : j ∈ I <;> simp [direction,a,form_sub,form_axis,hi]

theorem direction_kill {I S : Finset (Fin s)} {i : Fin s} (hi : i ∈ I) (ne : S ≠ I) :
    ∃ j, ∀ t : ZMod P, form S (direction I i j t) = 0 := by
  by_cases a : I ⊆ S
  · obtain ⟨j,hj,nj⟩ := not_subset.mp (show ¬ S ⊆ I from fun b => ne (Subset.antisymm b a))
    exact ⟨j,fun t => by simp [direction,nj,form_sub,form_axis,hj,a hi]⟩
  obtain ⟨j,hj,nj⟩ := not_subset.mp a
  exact ⟨j,fun t => by simp [direction,hj,form_axis,nj]⟩

variable [NeZero P]
theorem form_uniform {I : Finset (Fin s)} {i : Fin s} (hi : i ∈ I) :
    UniformForm (form (P := P) I) := by
  intro g
  rw [← avg_smear (fun x => g (form I x)) (axis i)]
  have e (x : Dirs s P) :
      avg univ (fun t => g (form I (x+axis i t))) = avg univ g := by
    simp only [form_add,form_axis,ite_eq_left hi]
    rw [← cyc_eq,cyc_shift,cyc_eq]
  simp only [e,avg_const univ_nonempty]

theorem subset_cs {α : Type} (sk : s ≤ k)
    (I : Finset (Fin s)) (nonempty : I.Nonempty) (f : ZMod P → ℝ)
    (A : Finset α) (S : α → Finset (Fin s)) (other : ∀ a ∈ A, S a ≠ I)
    (G : α → ZMod P → ℝ) (b : ∀ a ∈ A, ∀ z, |G a z| ≤ 1) :
    (avg univ (fun x => f (form I x) * ∏ a ∈ A, G a (form (S a) x)))^(2^k) ≤
    uniformU k f := by
  obtain ⟨i,hi⟩ := nonempty
  let r (j : Fin k) : Fin s := if h : j.val < s then ⟨j.val,h⟩ else i
  have sur : Function.Surjective r := by
    intro j
    refine ⟨j.castLE sk,?_⟩
    simp [r]
  let v (j : Fin k) : ZMod P →+ Dirs s P := direction I i (r j)
  have hit (j : Fin k) (x : Dirs s P) (t : ZMod P) : form I (x+v j t) = form I x + t := by
    rw [form_add,direction_hit hi]
  apply general_cs _ (form_uniform hi) v hit f A
    (fun a x => G a (form (S a) x)) (fun a m _ => b a m _)
  intro a m
  obtain ⟨j,d⟩ := direction_kill (P := P) hi (other a m)
  obtain ⟨l,rfl⟩ := sur j
  refine ⟨l,fun x t => ?_⟩
  simp only [v,form_add,d,add_zero]

#print axioms subset_cs
end Folk
