module

public import Erdos531FolkmanBounds.Tower4.WindowClasses

/-! REPORT7 §6 lines 284–290, 309–313. Assemble disjoint partitions
with a fixed long-part threshold, adding the two bounds. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def reward (H B : ℕ) (f : ℕ → ℝ) (A : Finset ℕ) :=
  if H ≤ A.card^B then |∑ i ∈ A, f i| else 0
def discarded (H B : ℕ) (A : Finset ℕ) : ℝ :=
  if A.card^B < H then (A.card:ℝ) else 0

def Quota (H B : ℕ) (f : ℕ → ℝ) (X : Finset ℕ) (v e : ℝ) : Prop :=
  ∃ D : Finset (Finset ℕ), (∀ A ∈ D, AP A) ∧ D.biUnion id = X ∧
    (D : Set (Finset ℕ)).PairwiseDisjoint id ∧ v ≤ ∑ A ∈ D, reward H B f A ∧
      (∑ A ∈ D, discarded H B A) ≤ e

theorem AP.nonempty {X : Finset ℕ} (a : AP X) : X.Nonempty := by
  obtain ⟨x,d,l,_,p,rfl⟩ := a
  exact ⟨_,mem_image_of_mem _ (mem_range.mpr p)⟩

namespace Quota
variable {H B : ℕ} {f : ℕ → ℝ} {X Y : Finset ℕ} {v e w d : ℝ}
theorem weaken (a : Quota H B f X v e) (val : w ≤ v) (err : e ≤ d) : Quota H B f X w d := by
  obtain ⟨D,p,h,t,u,r⟩ := a
  exact ⟨D,p,h,t,val.trans u,r.trans err⟩

theorem one (a : AP X) (b : v ≤ reward H B f X) (c : discarded H B X ≤ e) :
    Quota H B f X v e := by
  refine ⟨{X},?_,?_,?_,?_,?_⟩ <;> simp [a,b,c]

theorem long (a : AP X) (b : H ≤ X.card^B) (c : v ≤ |∑ i ∈ X, f i|) :
    Quota H B f X v 0 :=
  one a (by rwa [reward,ite_eq_left b]) (by rw [discarded,ite_eq_right b.not_gt])

theorem union (a : Quota H B f X v e) (b : Quota H B f Y w d) (xy : Disjoint X Y) :
    Quota H B f (X ∪ Y) (v+w) (e+d) := by
  obtain ⟨D,p,rfl,t,u,r⟩ := a
  obtain ⟨E,p',rfl,t',u',r'⟩ := b
  have cross (A) (m : A ∈ D) (C) (l : C ∈ E) : Disjoint A C :=
    xy.mono (fun _ h => mem_biUnion.mpr ⟨A,m,h⟩) (fun _ h => mem_biUnion.mpr ⟨C,l,h⟩)
  have dj : Disjoint D E := by
    apply disjoint_left.mpr
    intro A m l
    obtain ⟨i,hi⟩ := (p A m).nonempty
    exact disjoint_left.mp (cross A m A l) hi hi
  refine ⟨D ∪ E,?_,?_,?_,?_,?_⟩
  · intro A m
    exact (mem_union.mp m).elim (p A) (p' A)
  · ext i
    simp only [mem_biUnion,mem_union]
    grind
  · rw [coe_union]
    exact t.union t' (fun A m C l _ => cross A m C l)
  · rw [sum_union dj]; exact add_le_add u u'
  rw [sum_union dj]
  exact add_le_add r r'

theorem combine {α : Type} (s : Finset α) (g : α → Finset ℕ) (a b : α → ℝ)
    (dis : (s : Set α).PairwiseDisjoint g) (localQ : ∀ i ∈ s, Quota H B f (g i) (a i) (b i)) :
    Quota H B f (s.biUnion g) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅,?_,?_,?_,?_,?_⟩ <;> simp
  | insert i s hi ih =>
    have rest := ih (fun _ m _ l n => dis (mem_insert_of_mem m) (mem_insert_of_mem l) n)
      (fun j m => localQ j (mem_insert_of_mem m))
    have eq : (insert i s).biUnion g = g i ∪ s.biUnion g := by
      ext x
      simp
    rw [eq,sum_insert hi,sum_insert hi]
    apply (localQ i (mem_insert_self _ _)).union rest
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨j,m,w⟩ := mem_biUnion.mp v
    exact disjoint_left.mp (dis (mem_insert_self i s) (mem_insert_of_mem m)
      (by intro e; exact hi (e ▸ m))) u w

theorem residual (H B : ℕ) (f : ℕ → ℝ) (X : Finset ℕ) : Quota H B f X 0 X.card := by
  have a : (X : Set ℕ).PairwiseDisjoint (fun i => ({i} : Finset ℕ)) := by
    intro i _ j _ h
    simp [h]
  have b (i : ℕ) (_ : i ∈ X) : Quota H B f {i} 0 1 := by
    apply one
    · exact ⟨i,1,1,by decide,by decide,by simp⟩
    · unfold reward; split <;> simp
    unfold discarded
    split <;> simp
  simpa using combine X _ (fun _ => 0) (fun _ => 1) a b

theorem fill (a : Quota H B f X v e) (sub : X ⊆ Y) (cost : e + (Y.card:ℝ) ≤ d + X.card) :
    Quota H B f Y v d := by
  have dis : Disjoint X (Y \ X) := disjoint_sdiff_self_right
  have b := a.union (residual H B f (Y \ X)) dis
  rw [union_sdiff_of_subset sub,add_zero] at b
  apply b.weaken le_rfl
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  linarith

#print axioms combine
#print axioms fill
end Quota
end Folk
