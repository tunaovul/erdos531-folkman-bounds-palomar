module

public import Erdos531FolkmanBounds.Tower4.Boundary
public import Mathlib.Data.Nat.ModEq

/-! REPORT7 §6 line 309. Use one common phase across all residue
classes. Averaging over phases gives the same required global bound. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def windowPhase (q Z y : ℕ) := (y-1)/q % Z
def starts (q H Z w : ℕ) := (kept q H Z).filter (fun y => windowPhase q Z y = w)
def window (q Z y : ℕ) := (range Z).image (fun j => y+q*j)

variable {q H Z w y : ℕ}

theorem window_card (hq : 0 < q) (Z y : ℕ) : (window q Z y).card = Z := by
  have inj : Function.Injective (fun j => y+q*j) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)
  rw [window,card_image_of_injective _ inj,card_range]

theorem window_mem (a : y ∈ kept q H Z) : window q Z y ⊆ Icc 1 H := by
  intro x m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  rw [mem_range] at hi
  rw [kept_iff] at a
  rw [mem_Icc]
  have := Nat.mul_le_mul_left q (show i ≤ Z-1 by omega)
  omega

theorem disjoint_windows (hq : 0 < q) (H Z w : ℕ) :
    (starts q H Z w : Set ℕ).PairwiseDisjoint (window q Z) := by
  intro y hy z hz ne
  obtain ⟨my,ay⟩ := mem_filter.mp hy
  obtain ⟨mz,az⟩ := mem_filter.mp hz
  have py := (kept_iff.mp my).1
  have pz := (kept_iff.mp mz).1
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨i,hi,rfl⟩ := mem_image.mp a
  obtain ⟨j,hj,e⟩ := mem_image.mp b
  have a : Nat.ModEq Z ((z-1)/q) ((y-1)/q) := az.trans ay.symm
  have d : (z-1)/q+j = (y-1)/q+i := by
    rw [← Nat.add_mul_div_left _ _ hq,← Nat.add_mul_div_left _ _ hq]
    congr 1
    omega
  have t : j%Z = i%Z := a.add_left_cancel (congrArg (· % Z) d)
  rw [Nat.mod_eq_of_lt (mem_range.mp hj),Nat.mod_eq_of_lt (mem_range.mp hi)] at t
  subst j
  exact ne (Nat.add_right_cancel e.symm)

theorem pick_phase (hz : 0 < Z) {A : Finset ℕ} (sub : A ⊆ kept q H Z) :
    ∃ w ∈ range Z, A.card ≤ Z*(A ∩ starts q H Z w).card := by
  classical
  let g := windowPhase q Z
  have m : ∀ y ∈ A, g y ∈ range Z := fun _ _ => mem_range.mpr (Nat.mod_lt _ hz)
  have e : ∑ w ∈ range Z, (A ∩ starts q H Z w).card = A.card := by
    have b (w : ℕ) : A ∩ starts q H Z w = A.filter (fun y => g y = w) := by
      ext y
      simp only [starts,mem_inter,mem_filter,g]
      exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,sub a,b⟩⟩
    simp only [b]
    simpa using sum_fiberwise_of_maps_to m (fun _ => (1:ℕ))
  obtain ⟨w,mw,maxw⟩ := exists_max_image (range Z) (fun w => (A ∩ starts q H Z w).card)
    (nonempty_range_iff.mpr hz.ne')
  refine ⟨w,mw,?_⟩
  rw [← e]
  exact (sum_le_sum maxw).trans_eq (by rw [sum_const,card_range,smul_eq_mul])

def classStart (q Z w : ℕ) (p : ℕ × ℕ) := p.2 + q*(w + Z*p.1) + 1

theorem start_div (hq : 0 < q) (Z w : ℕ) (p : ℕ × ℕ) (hp : p.2 < q) :
    (classStart q Z w p-1)/q = w + Z*p.1 := by
  rw [classStart,Nat.add_sub_cancel,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hp,zero_add]

theorem starts_cover (hq : 0 < q) (hz : 0 < Z) (mw : w ∈ range Z) (H : ℕ) :
    H ≤ (starts q H Z w).card*Z + 2*q*Z := by
  let d := H/(q*Z)
  let s := range (d-1) ×ˢ range q
  have p : 0 < q*Z := by positivity
  rw [mem_range] at mw
  have m (t : ℕ × ℕ) (ht : t ∈ s) : t.1 < d-1 ∧ t.2 < q := by
    simpa only [s,mem_product,mem_range] using ht
  have inj : Set.InjOn (classStart q Z w) s := by
    intro a ma b mb eq
    have e : w + Z*a.1 = w + Z*b.1 := by
      rw [← start_div hq Z w a (m a ma).2,← start_div hq Z w b (m b mb).2,eq]
    have x := Nat.eq_of_mul_eq_mul_left hz (Nat.add_left_cancel e)
    simp only [classStart,x] at eq
    exact Prod.ext x (by omega)
  have sub : s.image (classStart q Z w) ⊆ starts q H Z w := by
    intro x mx
    obtain ⟨t,mt,rfl⟩ := mem_image.mp mx
    obtain ⟨a,b⟩ := m t mt
    rw [starts,mem_filter,windowPhase,start_div hq _ _ _ b,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt mw,kept_iff]
    refine ⟨⟨by unfold classStart; omega,?_⟩,rfl⟩
    have le : q*Z*(t.1+2) ≤ H := (Nat.mul_le_mul_left _ (by omega : t.1+2 ≤ d)).trans
      (Nat.mul_div_le H (q*Z))
    have e := Nat.mul_le_mul_left q (show w+1 ≤ Z by omega)
    have e' := Nat.mul_le_mul_left q (Nat.sub_le Z 1)
    unfold classStart
    nlinarith
  have t := card_le_card sub
  rw [card_image_of_injOn inj] at t
  unfold s at t
  rw [card_product,card_range,card_range] at t
  have low : H < q*Z*(d+1) := by
    unfold d
    rw [mul_add,mul_one]
    have u := Nat.mod_add_div H (q*Z)
    have v := Nat.mod_lt H p
    omega
  have u := Nat.mul_le_mul_right Z t
  have v := Nat.mul_le_mul_left (q*Z) (by omega : d+1 ≤ d-1+2)
  nlinarith

#print axioms starts_cover
#print axioms pick_phase
#print axioms disjoint_windows
end Folk
