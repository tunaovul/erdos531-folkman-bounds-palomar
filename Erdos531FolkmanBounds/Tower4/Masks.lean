module

public import Erdos531FolkmanBounds.Tower4.Directions

/-! REPORT7 §7 line 352. Insert the singleton domain masks. When
the singleton is the target, the support hypothesis absorbs its mask. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

abbrev Subsets (s : ℕ) := Finset (Fin s)
variable {s k h P : ℕ}

def spanLen (I : Subsets s) (h : ℕ) := if I.card = 1 then h else s*h

theorem span_range {I : Subsets s} (a : I.Nonempty) (h : ℕ) :
    h ≤ spanLen I h ∧ spanLen I h ≤ s*h := by
  have p := (card_pos.mpr a).trans_le (card_le_univ I)
  rw [Fintype.card_fin] at p
  have u : h ≤ s*h := Nat.le_mul_of_pos_left _ p
  unfold spanLen
  split <;> simp [u]

theorem sum_domain (I : Subsets s) {x : Fin s → ℕ} (hx : x ∈ cart (Icc 1 h) s) :
    ∑ i ∈ I, x i ≤ I.card*h := by
  simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s := I)
    (fun i _ => (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).2))

theorem span_mem {I : Subsets s} (a : I.Nonempty) {x : Fin s → ℕ}
    (hx : x ∈ cart (Icc 1 h) s) : ∑ i ∈ I, x i ∈ Icc 1 (spanLen I h) := by
  obtain ⟨i,hi⟩ := a
  rw [mem_Icc]
  refine ⟨(mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1.trans
    (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hi), (sum_domain I hx).trans ?_⟩
  unfold spanLen
  split
  · next e => rw [e,one_mul]
  exact Nat.mul_le_mul_right _ (by simpa using card_le_univ I)

def forms (I : Subsets s) (f : ℕ → ℝ) (G : Subsets s → ℕ → ℝ) (x : Fin s → ℕ) :=
  f (∑ i ∈ I, x i) * ∏ J ∈ univ.erase I, G J (∑ i ∈ J, x i)

def mask (P h : ℕ) (G : Subsets s → ℕ → ℝ) (J : Subsets s) (z : ZMod P) :=
  if J.card = 1 ∧ z.val ∉ Icc 1 h then 0 else G J z.val

def masked (P h : ℕ) (I : Subsets s) (f : ℕ → ℝ) (G : Subsets s → ℕ → ℝ)
    (x : Dirs s P) :=
  liftC P f (form I x) * ∏ J ∈ univ.erase I, mask P h G J (form J x)

theorem masked_in {I : Subsets s} (f : ℕ → ℝ) (G : Subsets s → ℕ → ℝ)
    (large : s*h < P) {x : Fin s → ℕ} (hx : x ∈ cart (Icc 1 h) s) :
    masked P h I f G (fun i => x i) = forms I f G x := by
  have p : NeZero P := ⟨by omega⟩
  have val (J : Subsets s) :
      (form J (fun i => (x i : ZMod P))).val = ∑ i ∈ J, x i := by
    have b := (sum_domain J hx).trans (Nat.mul_le_mul_right h
      (by simpa using card_le_univ J : J.card ≤ s))
    rw [form,← Nat.cast_sum,ZMod.val_natCast_of_lt (b.trans_lt large)]
  rw [masked,forms,liftC,val]
  congr 1
  apply prod_congr rfl
  intro J _
  rw [mask,val,ite_eq_right]
  rintro ⟨m,b⟩
  have e := span_mem (card_pos.mp (by omega : 0 < J.card)) hx
  exact b (by simpa [spanLen,m] using e)

theorem masked_out [NeZero P] {I : Subsets s} {f : ℕ → ℝ} (G : Subsets s → ℕ → ℝ)
    (supp : ∀ i, i ∉ Icc 1 (spanLen I h) → f i = 0) {x : Fin s → ℕ}
    (hx : x ∈ cart (range P) s) (bad : x ∉ cart (Icc 1 h) s) :
    masked P h I f G (fun i => x i) = 0 := by
  rw [cart,Fintype.mem_piFinset] at bad
  push Not at bad
  obtain ⟨j,hj⟩ := bad
  have p := mem_range.mp (Fintype.mem_piFinset.mp hx j)
  by_cases eq : I = {j}
  · subst I
    rw [masked,liftC,form,sum_singleton,ZMod.val_natCast_of_lt p,
      supp _ (by simpa [spanLen] using hj),zero_mul]
  rw [masked,prod_eq_zero (mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩),mul_zero]
  rw [mask,form,sum_singleton,ZMod.val_natCast_of_lt p,ite_eq_left ⟨card_singleton _,hj⟩]

theorem masked_sum [NeZero P] {I : Subsets s} (a : I.Nonempty) {f : ℕ → ℝ}
    (G : Subsets s → ℕ → ℝ) (supp : ∀ i, i ∉ Icc 1 (spanLen I h) → f i = 0)
    (large : s*h < P) :
    avg univ (masked P h I f G) =
      (∑ x ∈ cart (Icc 1 h) s, forms I f G x) / (P:ℝ)^s := by
  have e : (univ : Finset (Dirs s P)) = cart univ s := by
    ext x
    simp [cart]
  have sub : cart (Icc 1 h) s ⊆ cart (range P) s := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      (((mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).2.trans (span_range a h).1).trans_lt
        ((span_range a h).2.trans_lt large))
  rw [e,← cart_cast,avg,cart_card,card_range,Nat.cast_pow,← sum_subset sub]
  · exact congrArg (fun t : ℝ => t / (P:ℝ)^s) (sum_congr rfl fun _ hx => masked_in f G large hx)
  exact fun _ hx b => masked_out G supp hx b

#print axioms masked_sum
end Folk
