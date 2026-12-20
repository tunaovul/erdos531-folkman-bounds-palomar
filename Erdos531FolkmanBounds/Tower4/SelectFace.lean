module

public import Erdos531FolkmanBounds.Tower4.Faces

/-! REPORT7 §5.2. Selecting the plane that witnesses a large conditional variance. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k n : ℕ}
theorem SlotPD.tail {f : Tup (n+1) → ℂ} (h : SlotPD f) (t : ℤ) :
    SlotPD (fun x => f (join t x)) := by
  intro x i
  simpa only [join_update_succ] using h (join t x) i.succ

def SlotPD.plane {f : Tup (n+2) → ℂ} (h : SlotPD f) (y : Tup n) : Plane where
  W x t := f (join t (join x y))
  μ x := (h.nonempty (join x y)).2.choose
  rows x := (h.nonempty (join x y)).2.choose_spec
  rowPeriod x := (h.nonempty (join x y)).1
  cols t := (h.tail t).nonempty y
  bounded x t := (h.nonempty (join x y)).bound t

def Input.face (F : Input k (n+2)) (e : Fin (n+2) ≃ Fin F.arity) : Face k n where
  wt := F.w (e 0)
  wx := F.w (e (Fin.succ 0))
  wy i := F.w (e i.succ.succ)
  px := F.wpos _
  pt := F.wpos _
  py _ := F.wpos _
  budget := by
    have h := (e.sum_comp F.w).le.trans F.budget
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,← add_assoc] at h
    exact h
  W := ((show SlotPD F.W from F.pd).perm e).plane
  varies y i x t := ((((show SlotPD F.W from F.pd).perm e).tail t).tail x) y i

theorem Input.face_slot (F : Input k (n+2)) (e : Fin (n+2) ≃ Fin F.arity)
    (q : ℕ) {N : ℕ} (hn : 0 < N) :
    ((F.face e).zoom q).gap N = slotVar N (F.grid q) (e 0) := by
  rw [← slot_perm e N _ 0,slot_first hn,vec_join,vec_swap]
  have eq (x t : ℤ) (y : Tup n) : F.grid q (join t (join x y) ∘ e.symm) =
      (((F.face e).zoom q).W y).W x t := by
    change F.W (stretch F.w q (join t (join x y) ∘ e.symm)) = _
    rw [← stretch_perm,stretch_join,stretch_join]
    simp only [Face.zoom,face,SlotPD.plane,Plane.zoom,Function.comp_apply,Nat.cast_pow]
  simp only [Face.gap,Plane.R,Plane.J,variance,eq]

def Input.lower (F : Input k (n+2)) (h : F.arity ≤ n+1) : Input k (n+1) :=
  ⟨F.arity,F.pos,h,F.w,F.wpos,F.budget,F.W,F.bounded,F.pd⟩

def Input.rescale {d : ℕ} (F : Input k d) (q : ℕ) : Input k d :=
  ⟨F.arity,F.pos,F.dim,F.w,F.wpos,F.budget,F.grid q,
    fun _ => F.bounded _,(show SlotPD F.W from F.pd).stretching _ _⟩

theorem Input.var_rescale {d : ℕ} (F : Input k d) (q p N : ℕ) :
    (F.rescale q).var p N = F.var (q*p) N := by
  have eq : (F.rescale q).grid p = F.grid (q*p) := by
    funext x
    exact congrArg F.W (stretch_mul F.w q p x).symm
  unfold Input.var
  rw [eq]
  rfl

def Input.axes (F : Input k (n+2)) (h : F.arity = n+2) (i : Fin (n+2)) :=
  (Equiv.swap 0 i).trans (finCongr h.symm)

theorem Input.pick (F : Input k (n+2)) (h : F.arity = n+2) (q : ℕ) {N : ℕ}
    (hn : 0 < N) {s : ℝ} (bad : (↑(n+2:ℕ):ℝ)*s < F.var q N) :
    ∃ i, s < ((F.face (F.axes h i)).zoom q).gap N := by
  rw [← congrArg (Nat.cast : ℕ → ℝ) h] at bad
  obtain ⟨i,hi⟩ := large_slot hn (f := F.grid q) bad
  obtain ⟨j,rfl⟩ := (finCongr h.symm).surjective i
  refine ⟨j,?_⟩
  rwa [face_slot _ _ _ hn,axes,Equiv.trans_apply,Equiv.swap_apply_left]

#print axioms Input.pick
end Folk
