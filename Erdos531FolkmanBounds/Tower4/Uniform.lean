module

public import Erdos531FolkmanBounds.Tower4.CubeFaces

/-! Finite uniform averages and product distributions for §§6–7. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {α β : Type} {n : ℕ}
def avg (s : Finset α) (f : α → ℝ) := (∑ x ∈ s, f x) / s.card
def cart (s : Finset α) (n : ℕ) := Fintype.piFinset (fun _ : Fin n => s)
theorem cart_card (s : Finset α) (n : ℕ) : (cart s n).card = s.card^n := by
  simp [cart,Fintype.card_piFinset]

theorem cart_join (s : Finset α) (f : (Fin (n+1) → α) → ℝ) :
    (∑ x ∈ cart s (n+1), f x) =
      ∑ t ∈ s, ∑ y ∈ cart s n, f (Fin.cons t y) := by
  let g (p : α × (Fin n → α)) : Fin (n+1) → α := Fin.cons p.1 p.2
  have inj : Function.Injective g := by
    rintro ⟨t,x⟩ ⟨u,y⟩ h
    apply Prod.ext
    · exact congrFun h 0
    exact funext fun i => by simpa [g] using congrFun h i.succ
  classical
  have eq : cart s (n+1) = (s ×ˢ cart s n).image g := by
    ext x
    simp only [cart,Fintype.mem_piFinset,mem_image,mem_product]
    constructor
    · intro m
      refine ⟨(x 0,fun i => x i.succ),⟨m _,fun i => m _⟩,?_⟩
      funext i
      cases i using Fin.cases <;> simp [g]
    rintro ⟨⟨t,y⟩,⟨m,l⟩,rfl⟩ i
    cases i using Fin.cases with
    | zero => exact m
    | succ i => simpa only [g,Fin.cons_succ] using l i
  rw [eq,sum_image inj.injOn,sum_product]

theorem avg_join (s : Finset α) (f : (Fin (n+1) → α) → ℝ) :
    avg (cart s (n+1)) f = avg s (fun t => avg (cart s n) (fun y => f (Fin.cons t y))) := by
  unfold avg
  rw [cart_join,cart_card,cart_card,← sum_div,pow_succ,Nat.cast_mul,div_mul_eq_div_div]

theorem avg_zero (s : Finset α) (f : (Fin 0 → α) → ℝ) :
    avg (cart s 0) f = f Fin.elim0 := by
  have eq : cart s 0 = {Fin.elim0} := by
    ext x
    rw [cart,Fintype.mem_piFinset,mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim _ _)
  simp [avg,eq]

theorem avg_const {s : Finset α} (h : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have p := card_pos.mpr h
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_swap (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg s (fun x => avg t (f x)) = avg t (fun y => avg s (fun x => f x y)) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem avg_mul (s : Finset α) (f : α → ℝ) (c : ℝ) :
    avg s (fun x => c * f x) = c * avg s f := by rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_mono {s : Finset α} {f g : α → ℝ} (le : ∀ i ∈ s, f i ≤ g i) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum le) (Nat.cast_nonneg _)

theorem avg_add (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_sub (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => f x - g x) = avg s f - avg s g := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_image {s : Finset α} [DecidableEq β] {e : α → β} (inj : Set.InjOn e s)
    (f : β → ℝ) : avg (s.image e) f = avg s (fun x => f (e x)) := by
  rw [avg,avg,sum_image inj,card_image_of_injOn inj]

variable {P : ℕ} [NeZero P]
theorem cyc_eq (f : ZMod P → ℝ) : cycMean f = avg univ f := by
  simp [cycMean,avg,ZMod.card]

theorem cyc_shift (f : ZMod P → ℝ) (x : ZMod P) :
    cycMean (fun y => f (x+y)) = cycMean f := by
  unfold cycMean
  exact congrArg (fun a : ℝ => a / P) (Equiv.sum_comp (Equiv.addLeft x) f)

theorem cyc_range (f : ZMod P → ℝ) : cycMean f = avg (range P) (fun i => f i) := by
  have e : (range P).image (fun x : ℕ => (x : ZMod P)) = univ := by
    ext x
    exact iff_of_true (mem_image.mpr ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩)
      (mem_univ _)
  have h : Set.InjOn (fun x : ℕ => (x : ZMod P)) ↑(range P) := by
    intro i hi j hj eq
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val eq
  rw [cyc_eq,← e,avg_image h]

#print axioms avg_join
#print axioms cyc_range
end Folk
