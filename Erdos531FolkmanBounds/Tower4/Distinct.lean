module

public import Erdos531FolkmanBounds.Tower4.Probability

/-! REPORT7 §7 line 367. Replace a duplicated coordinate by a free
index. Given the colliding pair the operation is injective. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk
variable {m : ℕ}

def domain (P : Fin m → Prog) := Fintype.piFinset fun i => range (P i).len
def values (P : Fin m → Prog) (x : Fin m → ℕ) (i : Fin m) := (P i).atIndex (x i)
theorem domain_card (P : Fin m → Prog) : (domain P).card = ∏ i, (P i).len := by
  simp [domain,Fintype.card_piFinset]

theorem domain_nonempty (P : Fin m → Prog) : (domain P).Nonempty :=
  ⟨fun _ => 0,Fintype.mem_piFinset.mpr fun i => mem_range.mpr (P i).hl⟩

theorem Prog.injective (P : Prog) : Function.Injective P.atIndex :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left P.hd (Nat.add_left_cancel h)

theorem Prog.positive (P : Prog) (x : ℕ) : 0 < P.atIndex x :=
  lt_of_lt_of_le P.hs (Nat.le_add_right _ _)

def clashes (P : Fin m → Prog) (i j : Fin m) :=
  (domain P).filter fun x => i ≠ j ∧ values P x i = values P x j

theorem clash_card (P : Fin m → Prog) (i j : Fin m) :
    (clashes P i j).card * (P i).len ≤ (domain P).card := by
  let f (x : (Fin m → ℕ) × ℕ) := Function.update x.1 i x.2
  let S := clashes P i j ×ˢ range (P i).len
  have maps (p) (a : p ∈ S) : f p ∈ domain P := by
    obtain ⟨u,v⟩ := mem_product.mp a
    apply Fintype.mem_piFinset.mpr
    intro l
    by_cases h : l = i
    · subst l; simpa [f] using v
    rw [show f p = Function.update p.1 i p.2 from rfl,Function.update_of_ne h]
    exact Fintype.mem_piFinset.mp (mem_filter.mp u).1 _
  have inj : Set.InjOn f S := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy eq
    obtain ⟨ne,cx⟩ := (mem_filter.mp (mem_product.mp hx).1).2
    have cy := (mem_filter.mp (mem_product.mp hy).1).2.2
    have same (l) (h : l ≠ i) : x l = y l := by
      simpa [f,Function.update_of_ne h] using congrFun eq l
    have step : values P x j = values P y j := congrArg _ (same j ne.symm)
    apply Prod.ext
    · funext l
      by_cases t : l = i
      · subst l
        exact (P i).injective (cx.trans (step.trans cy.symm))
      exact same _ t
    simpa [f] using congrFun eq i
  simpa [S] using card_le_card_of_injOn f maps inj

theorem no_injection {s : Finset (Fin m → ℕ)} (P : Fin m → Prog)
    (sub : s ⊆ domain P) (bad : ∀ x ∈ s, ¬ Function.Injective (values P x))
    {L : ℕ} (large : ∀ i, L ≤ (P i).len) :
    s.card*L ≤ m^2*(domain P).card := by
  let C (p : Fin m × Fin m) := clashes P p.1 p.2
  have cover : s ⊆ univ.biUnion C := by
    intro x hx
    have t := bad x hx
    unfold Function.Injective at t
    push Not at t
    obtain ⟨i,j,e,ne⟩ := t
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨sub hx,ne,e⟩⟩
  apply (Nat.mul_le_mul_right L ((card_le_card cover).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply le_trans (sum_le_sum (s := univ) (fun p _ =>
    (Nat.mul_le_mul_left (C p).card (large p.1)).trans (clash_card P p.1 p.2)))
  simp [sq]

theorem section7_of_count (count : Counting) : Section7 := by
  intro k n χ hk size
  by_contra fail
  obtain ⟨P,c,_,_,long,success⟩ := count k k n χ hk (by omega) le_rfl fail size
  have all (x) (hx : x ∈ successes P n χ c) : ¬ Function.Injective (values P x) := by
    intro inj
    have e := (mem_filter.mp hx).2
    have u : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    exact fail ⟨values P x,inj,fun i => (P i).positive _,(e _ u).1,c,fun T t => (e T t).2⟩
  have len (i : Fin k) : E k k ≤ (P i).len := by
    have h := size.trans (long i)
    rw [sq,pow_mul] at h
    have p : 0 < E k k := (bigB_pos k).trans_le (E_lower hk (by omega))
    exact Nat.lt_two_pow_self.le.trans (le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _) h)
  have b := no_injection P (s := successes P n χ c) (filter_subset _ _) all len
  rw [← domain_card] at success
  have t := Nat.mul_le_mul_left (k^2) success
  have z : 0 < (successes P n χ c).card := Nat.pos_of_mul_pos_left
    ((card_pos.mpr (domain_nonempty P)).trans_le success)
  exact (Nat.mul_lt_mul_of_pos_left (collision_cost hk) z).not_ge
    ((b.trans t).trans_eq (by ring))

#print axioms section7_of_count
end Folk
