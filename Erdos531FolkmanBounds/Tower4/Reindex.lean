module

public import Erdos531FolkmanBounds.Tower4.VectorChange

/-! REPORT7 §5.2 line 253. Move a selected slot to the first position. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {m n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

theorem vec_perm (e : Fin n ≃ Fin m) (N : ℕ) (f : Tup m → V) :
    vecAv N (fun x => f (x ∘ e.symm)) = vecAv N f := by
  let g (x : Tup n) : Tup m := x ∘ e.symm
  have inj : Function.Injective g := by
    intro x y eq
    exact funext fun i => by simpa [g] using congrFun eq (e i)
  have eq : xs N m = (xs N n).image g := by
    ext y
    simp only [xs,mem_image,Fintype.mem_piFinset]
    constructor
    · intro h
      exact ⟨y ∘ e,fun i => h _,funext fun j => by simp [g]⟩
    rintro ⟨x,h,rfl⟩ j
    exact h _
  change _ = ∑ x ∈ xs N m, (∏ i, D N (x i)) • f x
  rw [eq,sum_image inj.injOn]
  apply sum_congr rfl
  intro x _
  have h := e.symm.prod_comp (fun i => D N (x i))
  exact congrArg (fun a : ℝ => a • f (g x)) h.symm

theorem reindex_update (e : Fin n ≃ Fin m) (x : Tup n) (i : Fin n) (t : ℤ) :
    (Function.update x i t) ∘ e.symm = Function.update (x ∘ e.symm) (e i) t := by
  ext j
  obtain ⟨j,rfl⟩ := e.surjective j
  by_cases h : j = i
  · simp [h]
  simp [Function.update_of_ne h,Function.update_of_ne (e.injective.ne h)]

theorem slot_perm (e : Fin n ≃ Fin m) (N : ℕ) (f : Tup m → ℂ) (i : Fin n) :
    slotVar N (fun x => f (x ∘ e.symm)) i = slotVar N f (e i) := by
  simp only [slotVar,reindex_update]
  exact vec_perm e N (fun x => variance N fun t => f (Function.update x (e i) t))

theorem SlotPD.perm {f : Tup m → ℂ} (h : SlotPD f) (e : Fin n ≃ Fin m) :
    SlotPD (fun x => f (x ∘ e.symm)) := by
  intro x i
  simp only [reindex_update]
  exact h _ _

theorem stretch_perm (e : Fin n ≃ Fin m) (w : Fin m → ℕ) (x : Tup n) (q : ℕ) :
    stretch (w ∘ e) q x ∘ e.symm = stretch w q (x ∘ e.symm) := by
  funext i
  simp [stretch]

#print axioms slot_perm
end Folk
