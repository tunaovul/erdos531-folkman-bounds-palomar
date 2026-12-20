module

public import Erdos531FolkmanBounds.Tower4.Repair
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Finite weighted counting for §3.3. Only lower bounds on the
contribution of disjoint families of configurations are needed. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk
abbrev Link := Vertex × Vertex
def dx (u : Link) := u.1.1 - u.2.1
def dy (u : Link) := u.1.2 - u.2.2
def links (P : Law Vertex) (h : ℤ) :=
  (P.supp ×ˢ P.supp).filter fun u => dx u = h
def wt (P : Law Vertex) (u : Link) := P.wt u.1 * P.wt u.2
def weigh {α : Type} (f : α → ℝ) (s : Finset α) := ∑ i ∈ s, f i
def qMass (P : Law Vertex) (L : ℕ) (S : Finset Link) := (L:ℝ)*weigh (wt P) S
def tuples (P : Law Vertex) (m : ℕ) :=
  Fintype.piFinset fun _ : Fin m => P.supp
def config (P : Law Vertex) (m : ℕ) (p : Vertex → Prop) :=
  ∑ z ∈ tuples P m, if p (signedSum z) then ∏ i, P.wt (z i) else 0

theorem mem_links {P : Law Vertex} {h : ℤ} {u : Link} :
    u ∈ links P h ↔ (u.1 ∈ P.supp ∧ u.2 ∈ P.supp) ∧ dx u = h := by
  simp [links]
theorem wt_nn {P : Law Vertex} {h : ℤ} {u : Link} (hu : u ∈ links P h) :
    0 ≤ wt P u := by
  obtain ⟨⟨a,b⟩,-⟩ := mem_links.mp hu
  exact mul_nonneg (P.nn _ a) (P.nn _ b)

theorem weigh_prod {α β : Type} (f : α → ℝ) (g : β → ℝ) (s : Finset α) (t : Finset β) :
    weigh (fun p : α × β => f p.1 * g p.2) (s ×ˢ t) = weigh f s * weigh g t := by
  simp [weigh, sum_product, sum_mul, mul_sum]
  exact sum_comm

theorem links_mass (P : Law Vertex) (L : ℕ) (h : ℤ) :
    qMass P L (links P h) = pairMass P L h := by
  unfold qMass pairMass
  congr 1
  rw [weigh,links,sum_filter,sum_product]
  apply sum_congr rfl
  intro z _
  rw [row,Law.mass,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [dx,wt,mul_ite,mul_zero]
  simp only [show z.1 - v.1 = h ↔ v.1 = z.1 - h by omega]

theorem pack {ι α : Type} (I : Finset ι) (S : ι → Finset α)
    {P : Law Vertex} {m : ℕ} (p : Vertex → Prop)
    (f : α → Fin m → Vertex) (w : α → ℝ) (key : α → ι)
    (inj : Function.Injective f)
    (valid : ∀ i ∈ I, ∀ u ∈ S i, key u = i ∧ f u ∈ tuples P m ∧ p (signedSum (f u)))
    (weight : ∀ u, w u = ∏ j, P.wt (f u j)) :
    ∑ i ∈ I, weigh w (S i) ≤ config P m p := by
  have dis : (I : Set ι).PairwiseDisjoint S := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun u hui huj =>
      hne ((valid i hi u hui).1.symm.trans (valid j hj u huj).1)
  let F (z : Fin m → Vertex) := if p (signedSum z) then ∏ i, P.wt (z i) else 0
  have good (u) (h : u ∈ I.biUnion S) : f u ∈ tuples P m ∧ p (signedSum (f u)) := by
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp h
    exact (valid i hi u hu).2
  unfold weigh
  rw [← sum_biUnion dis]
  calc
    _ = ∑ z ∈ (I.biUnion S).image f, F z := by
      rw [sum_image inj.injOn]
      exact sum_congr rfl fun u hu => (weight u).trans (ite_eq_left (good u hu).2).symm
    _ ≤ ∑ z ∈ tuples P m, F z := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact (good u hu).1
      intro z hz _
      unfold F
      split
      · exact prod_nonneg fun i _ => P.nn _ (Fintype.mem_piFinset.mp hz i)
      exact le_rfl

def four (p : Link × Link) : Fin 4 → Vertex := ![p.1.1,p.2.2,p.1.2,p.2.1]
def three (p : Link × Vertex) : Fin 3 → Vertex := ![p.2,p.1.2,p.1.1]
def six (p : Link × Link × Link) : Fin 6 → Vertex :=
  ![p.1.1,p.2.1.1,p.2.2.2,p.1.2,p.2.1.2,p.2.2.1]

theorem four_sum (p : Link × Link) :
    signedSum (four p) = (dx p.1 - dx p.2, dy p.1 - dy p.2) := by
  simp [signedSum, Fin.sum_univ_succ, four, sign, dx, dy, Prod.ext_iff]
  constructor <;> abel

theorem three_sum (p : Link × Vertex) :
    signedSum (three p) = (p.2.1 - dx p.1, p.2.2 - dy p.1) := by
  simp [signedSum, Fin.sum_univ_succ, three, sign, dx, dy, Prod.ext_iff]
  constructor <;> abel

theorem six_sum (p : Link × Link × Link) :
    signedSum (six p) = (dx p.1 + dx p.2.1 - dx p.2.2, dy p.1 + dy p.2.1 - dy p.2.2) := by
  simp [signedSum, Fin.sum_univ_succ, six, sign, dx, dy, Prod.ext_iff]
  constructor <;> abel

theorem four_inj : Function.Injective four := by
  intro p q h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 2))
    (Prod.ext (congrFun h 3) (congrFun h 1))
theorem three_inj : Function.Injective three := by
  intro p q h
  exact Prod.ext (Prod.ext (congrFun h 2) (congrFun h 1)) (congrFun h 0)
theorem six_inj : Function.Injective six := by
  intro p q h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 3))
    (Prod.ext (Prod.ext (congrFun h 1) (congrFun h 4))
      (Prod.ext (congrFun h 5) (congrFun h 2)))

theorem four_mem {P : Law Vertex} {p : Link × Link} {h j : ℤ}
    (a : p.1 ∈ links P h) (b : p.2 ∈ links P j) : four p ∈ tuples P 4 := by
  obtain ⟨⟨a₁,a₂⟩,-⟩ := mem_links.mp a
  obtain ⟨⟨b₁,b₂⟩,-⟩ := mem_links.mp b
  apply Fintype.mem_piFinset.mpr
  intro i
  fin_cases i <;> simp [four,a₁,a₂,b₁,b₂]
theorem three_mem {P : Law Vertex} {p : Link × Vertex} {h : ℤ}
    (a : p.1 ∈ links P h) (b : p.2 ∈ P.supp) : three p ∈ tuples P 3 := by
  obtain ⟨⟨a₁,a₂⟩,-⟩ := mem_links.mp a
  apply Fintype.mem_piFinset.mpr
  intro i
  fin_cases i <;> simp [three,a₁,a₂,b]
theorem six_mem {P : Law Vertex} {p : Link × Link × Link} {h j k : ℤ}
    (a : p.1 ∈ links P h) (b : p.2.1 ∈ links P j) (c : p.2.2 ∈ links P k) :
    six p ∈ tuples P 6 := by
  obtain ⟨⟨a₁,a₂⟩,-⟩ := mem_links.mp a
  obtain ⟨⟨b₁,b₂⟩,-⟩ := mem_links.mp b
  obtain ⟨⟨c₁,c₂⟩,-⟩ := mem_links.mp c
  apply Fintype.mem_piFinset.mpr
  intro i
  fin_cases i <;> simp [six,a₁,a₂,b₁,b₂,c₁,c₂]

theorem pack4 {P : Law Vertex} (I : Finset ℤ) (S : ℤ → Finset (Link × Link))
    (p : Vertex → Prop) (d : ℤ) (L : ℕ)
    (good : ∀ h ∈ I, ∀ u ∈ S h, u.1 ∈ links P (h+d) ∧ u.2 ∈ links P h ∧
      p (d,dy u.1 - dy u.2)) :
    ∑ h ∈ I, (L:ℝ)^2 * weigh (fun u => wt P u.1 * wt P u.2) (S h) ≤
      (L:ℝ)^2 * config P 4 p := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pack I S p four _ (fun u => dx u.2) four_inj
  · intro h mh u mu
    obtain ⟨a,b,c⟩ := good h mh u mu
    refine ⟨(mem_links.mp b).2, four_mem a b, ?_⟩
    rw [four_sum,(mem_links.mp a).2,(mem_links.mp b).2,add_sub_cancel_left]
    exact c
  intro u
  simp [Fin.prod_univ_succ,four,wt]
  ring

def errorAt (e : ℝ) (v : Vertex) := v.1 = 0 ∧ e < ‖v.2‖

theorem pack3 {P : Law Vertex} (I : Finset ℤ) (S : ℤ → Finset Link)
    (T : ℤ → Finset Vertex) (e : ℝ) (L : ℕ)
    (good : ∀ h ∈ I, ∀ u ∈ S h, ∀ z ∈ T h, u ∈ links P h ∧ z ∈ P.supp ∧
      z.1 = h ∧ e < ‖z.2 - dy u‖) :
    ∑ h ∈ I, qMass P L (S h) * weigh P.wt (T h) ≤ (L:ℝ) * config P 3 (errorAt e) := by
  simp only [qMass,mul_assoc,← weigh_prod,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pack I (fun h => S h ×ˢ T h) _ three _ (fun u => dx u.1) three_inj
  · intro h mh u mu
    obtain ⟨a,b,c,d⟩ := good h mh _ (mem_product.mp mu).1 _ (mem_product.mp mu).2
    refine ⟨(mem_links.mp a).2, three_mem a b, ?_⟩
    rw [three_sum,(mem_links.mp a).2,c,sub_self]
    exact ⟨rfl,d⟩
  intro u
  simp [Fin.prod_univ_succ,three,wt]
  ring

theorem pack6 {P : Law Vertex} (I : Finset (ℤ × ℤ)) (S : ℤ → Finset Link)
    (sub : ∀ h, S h ⊆ links P h) (e : ℝ) (L : ℕ)
    (bad : ∀ i ∈ I, ∀ u ∈ S i.1, ∀ v ∈ S i.2, ∀ z ∈ S (i.1+i.2),
      e < ‖dy u + dy v - dy z‖) :
    ∑ i ∈ I, qMass P L (S i.1) * qMass P L (S i.2) * qMass P L (S (i.1+i.2)) ≤
      (L:ℝ)^3 * config P 6 (errorAt e) := by
  let J (i : ℤ × ℤ) := S i.1 ×ˢ S i.2 ×ˢ S (i.1+i.2)
  let w (u : Link × Link × Link) := wt P u.1 * (wt P u.2.1 * wt P u.2.2)
  calc
    _ = (L:ℝ)^3 * ∑ i ∈ I, weigh w (J i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold J w qMass
      rw [weigh_prod (wt P) (fun u : Link × Link => wt P u.1 * wt P u.2), weigh_prod]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pack I J _ six w (fun u => (dx u.1, dx u.2.1)) six_inj
      · intro i hi u hu
        obtain ⟨a,bc⟩ := mem_product.mp hu
        obtain ⟨b,c⟩ := mem_product.mp bc
        have ha := sub _ a
        have hb := sub _ b
        have hc := sub _ c
        refine ⟨Prod.ext (mem_links.mp ha).2 (mem_links.mp hb).2, six_mem ha hb hc, ?_⟩
        rw [six_sum,(mem_links.mp ha).2,(mem_links.mp hb).2,(mem_links.mp hc).2,sub_self]
        exact ⟨rfl,bad i hi _ a _ b _ c⟩
      intro u
      simp [Fin.prod_univ_succ,six,w,wt]
      ring
#print axioms pack3
#print axioms pack4
#print axioms pack6
end Folk
