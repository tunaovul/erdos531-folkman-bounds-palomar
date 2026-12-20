module

public import Erdos531FolkmanBounds.Tower4.Convolution
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! REPORT7 §3.1 lines 123–125: vertical fibres of iterated sumsets. -/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise Classical
namespace Folk

def absc (A : Finset Vertex) := A.image Prod.fst
def fiber (A : Finset Vertex) := (A.filter fun z => z.1 = 0).image Prod.snd

theorem absc_size {W : Plane} {N L : ℕ} {hl : 0 < L} {r : ℝ} {P : Law Vertex}
    (rich : Rich W N L r hl P) :
    r^2/2 * L ≤ ((absc (P.supp.image (snap N))).card : ℝ) := by
  let X := absc (P.supp.image (snap N))
  have maps : ∀ z ∈ P.supp, z.1 ∈ X :=
    fun z hz => mem_image.mpr ⟨snap N z,mem_image_of_mem (snap N) hz,rfl⟩
  have p : (0:ℝ) < L := by exact_mod_cast hl
  have b : total P ≤ ∑ _x ∈ X, (1:ℝ)/L := by
    rw [total,Law.mass]
    simp only [ite_true]
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) maps]
    apply sum_le_sum
    intro x _
    apply le_trans _ (graph_row W hl x)
    rw [sum_filter,row,Law.mass]
    apply le_trans (b := ∑ z ∈ P.supp, if z.1 = x then (graph W hl).wt z else 0)
    · apply sum_le_sum
      intro z hz
      split
      · exact rich.2.2.1 z hz
      exact le_rfl
    apply le_trans (b := ∑ z ∈ (graph W hl).supp, if z.1 = x then (graph W hl).wt z else 0)
    · apply sum_le_sum_of_subset_of_nonneg rich.2.1
      intro z hz _
      split
      · exact (graph W hl).nn z hz
      exact le_rfl
    apply sum_le_sum
    intro z _
    split <;> exact le_rfl
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at b
  exact (le_div_iff₀ p).mp (rich.1.trans b)

theorem fiber_translate (A B : Finset Vertex) :
    (absc A).card * (fiber B).card ≤ (A+B).card := by
  have ex (x : ℤ) : ∃ a : Vertex, x ∈ absc A → a ∈ A ∧ a.1 = x := by
    by_cases h : x ∈ absc A
    · obtain ⟨a,m,e⟩ := mem_image.mp h
      exact ⟨a,fun _ => ⟨m,e⟩⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose f hf using ex
  have fy (y) (m : y ∈ fiber B) : ((0:ℤ),y) ∈ B := by
    obtain ⟨⟨x,y⟩,mx,rfl⟩ := mem_image.mp m
    obtain ⟨a,h⟩ := mem_filter.mp mx
    change x = 0 at h
    subst x
    exact a
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => f p.1 + ((0:ℤ),p.2))
  · intro p mp
    obtain ⟨x,y⟩ := mem_product.mp mp
    exact add_mem_add (hf _ x).1 (fy _ y)
  intro p mp q mq e
  have g := congrArg Prod.fst e
  simp only [Prod.fst_add,add_zero,(hf _ (mem_product.mp mp).1).2,
    (hf _ (mem_product.mp mq).1).2] at g
  dsimp only at e
  rw [g] at e
  have j := congrArg Prod.snd (add_left_cancel e)
  exact Prod.ext g j

theorem fiber_bound {A : Finset Vertex} {K' : ℝ} (h : 0 < ((absc A).card:ℝ))
    (hk : 1 ≤ K') (small : ((A-A).card:ℝ) ≤ K' * (absc A).card)
    (j l : ℕ) :
    ((fiber (j • A - l • A)).card:ℝ) ≤ K'^(j+l+2) := by
  have b : ((absc A).card:ℝ) ≤ A.card := by exact_mod_cast
    (card_image_le (s := A) (f := Prod.fst))
  have a : (0:ℝ) < A.card := lt_of_lt_of_le h b
  have ne : A.Nonempty := card_pos.mp (by exact_mod_cast a)
  have c : (A.card:ℝ) ≤ ((A-A).card:ℝ) := by
    obtain ⟨z,hz⟩ := ne
    have ineq := card_le_card_of_injOn (s := A) (t := A-A) (fun x => x-z)
      (fun _ hx => sub_mem_sub hx hz) (fun _ _ _ _ e => sub_left_inj.mp e)
    exact_mod_cast ineq
  have d : ((A-A).card:ℝ)/A.card ≤ K' :=
    (div_le_iff₀ a).mpr (small.trans (mul_le_mul_of_nonneg_left b (by linarith)))
  have pl := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ne A (j+1) l)
  simp only [NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast] at pl
  have eq : A + (j • A - l • A) = (j+1) • A - l • A := by
    rw [succ_nsmul,add_comm (j • A),sub_eq_add_neg,sub_eq_add_neg,add_assoc]
  have size := fiber_translate A (j • A - l • A)
  rw [eq] at size
  apply le_of_mul_le_mul_left _ h
  calc
    _ ≤ (((j+1) • A - l • A).card:ℝ) := by exact_mod_cast size
    _ ≤ _ := pl
    _ ≤ K'^(j+1+l) * (K'*(absc A).card) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) d _) (c.trans small) (by positivity)
        (pow_nonneg (by linarith) _)
    _ = _ := by rw [show j+l+2 = j+1+l+1 by omega,pow_succ]; ring

theorem rich_fiber {W : Plane} {N L : ℕ} (hn : 0 < N) {hl : 0 < L} {r : ℝ}
    (hr : 0 < r) (sm : r ≤ 1/2^30) {P : Law Vertex} (rich : Rich W N L r hl P)
    (j l : ℕ) (size : j+l ≤ 6) :
    let A := P.supp.image (snap N)
    ((fiber (j • A - l • A)).card : ℝ) ≤ r⁻¹^6600 := by
  intro A
  have b : r^2/2 * L ≤ ((absc A).card : ℝ) := absc_size rich
  have c : ((A-A).card:ℝ) ≤ r⁻¹^810 * L := difference_bound W hn hl hr sm rich
  have u : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (by linarith)
  have k : r⁻¹^810 * L ≤ r⁻¹^814 * (absc A).card := by
    apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ r⁻¹^814))
    have g : 2*r^2 ≤ 1 := by nlinarith
    rw [inv_pow,inv_pow,show r^814 = r^810*r^2*r^2 by ring]
    field_simp
    linarith
  apply (fiber_bound (lt_of_lt_of_le (by positivity) b) (one_le_pow₀ u) (c.trans k) j l).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ u (by omega)
#print axioms rich_fiber
end Folk
