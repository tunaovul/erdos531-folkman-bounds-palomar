module

public import Erdos531FolkmanBounds.Tower4.Rate

/-! REPORT7 §7 line 346. Telescope one factor at a time. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {s m k h D n : ℕ} {P : Prog} {χ : ℕ → Bool} {c : Bool}

theorem prod_split_last {β : Type} [CommMonoid β] (f : Subsets (m+1) → β) :
    (∏ I, f I) = (∏ I : Subsets m, f (I.image Fin.castSucc)) *
      ∏ I : Subsets m, f (insert (Fin.last m) (I.image Fin.castSucc)) := by
  have inj : Function.Injective (fun I : Subsets m => I.image Fin.castSucc) := by
    intro I J e
    dsimp only at e
    ext i
    simpa using (show i.castSucc ∈ I.image Fin.castSucc ↔ i.castSucc ∈ J.image Fin.castSucc by rw [e])
  have u : (univ : Subsets (m+1)).erase (Fin.last m) = univ.image Fin.castSucc := by
    ext i
    cases i using Fin.lastCases <;> simp
  rw [prod_split (Fin.last m),u,powerset_image,powerset_univ,
    prod_image inj.injOn,prod_image inj.injOn]

theorem replaced_prod (g : ℕ → ℝ) (α : ℝ) (x : Fin m → ℕ) (t : ℕ) :
    systemProd (payload g α (tops m)) (Fin.snoc x t) =
      α^(2^m)*sumsProd g x := by
  rw [systemProd,prod_split_last,mul_comm]
  have e (I : Subsets m) : Fin.last m ∉ I.image Fin.castSucc := by simp
  simp only [payload,mem_tops,e,mem_insert_self,ite_true,ite_false,prod_const,card_univ,
    Fintype.card_finset,Fintype.card_fin,Finset.image_eq_empty,
    sum_image (Fin.castSucc_injective m).injOn,Fin.snoc_castSucc,sumsProd,systemProd,
    notMem_empty]

theorem replaced_avg (g : ℕ → ℝ) (R : Fin m → Prog) (P : Prog) (α : ℝ) :
    joint (stack R P) (systemProd (payload g α (tops m))) = α^(2^m)*rate R g := by
  rw [joint_stack]
  simp only [Prog.avgOn,replaced_prod,avg_const P.nonempty,rate,joint,avg_mul]

theorem remove_factor (I : Subsets s) (a : I.Nonempty)
    {V : Finset (Subsets s)} (ne : I ∉ V) (g : ℕ → ℝ) (P : Prog) (x : Fin s → ℕ) :
    systemProd (payload g (P.avgOn g) V) x -
    systemProd (payload g (P.avgOn g) (insert I V)) x =
    forms I (center P g) (payload g (P.avgOn g) V) x := by
  let F := payload g (P.avgOn g) V
  let F' := payload g (P.avgOn g) (insert I V)
  have t : (∏ J ∈ univ.erase I, F' J (∑ j ∈ J, x j)) =
      ∏ J ∈ univ.erase I, F J (∑ j ∈ J, x j) := by
    apply prod_congr rfl
    intro J m
    simp [F,F',payload,(mem_erase.mp m).1]
  unfold systemProd
  rw [← mul_prod_erase _ (fun J => F J (∑ j ∈ J, x j)) (mem_univ I),
    ← mul_prod_erase _ (fun J => F' J (∑ j ∈ J, x j)) (mem_univ I),t,← sub_mul]
  simp [F,F',payload,ne,a.ne_empty,center,forms]

theorem Layout.replace {R : Fin m → Prog} (a : Layout k D h R P)
    (no : NoRise k n h χ c P) (V : Finset (Subsets (m+1))) (sub : V ⊆ tops m) :
    let g := colourInd n χ c
    joint (stack R P) (systemProd (payload g (P.avgOn g) V)) ≤
      rate (stack R P) g + V.card*(8*csError k) := by
  intro g
  induction V using Finset.induction_on with
  | empty =>
    simp [rate]
    exact le_rfl
  | insert I V ne ih =>
    have top := (mem_tops _).mp (sub (mem_insert_self _ _))
    have t := ih (fun _ m => sub (mem_insert_of_mem m))
    have b : GoodFactors I (payload g (P.avgOn g) V) := by
      intro J _ z
      unfold payload
      split
      · exact (abs_of_nonneg (P.bounds n χ c).1).le.trans (P.bounds n χ c).2
      split
      · simp
      exact colour_abs _ _ _ _
    have q := a.term no top b
    have d : joint (stack R P) (forms I (center P g) (payload g (P.avgOn g) V)) =
        joint (stack R P) (systemProd (payload g (P.avgOn g) V)) -
        joint (stack R P) (systemProd (payload g (P.avgOn g) (insert I V))) := by
      unfold joint
      rw [← avg_sub]
      exact avg_congr fun _ _ => (remove_factor I ⟨_,top⟩ ne g P _).symm
    have e : -(8*csError k) ≤ joint (stack R P) (forms I (center P g)
        (payload g (P.avgOn g) V)) := q
    rw [d] at e
    rw [card_insert_of_notMem ne,Nat.cast_succ]
    linarith
theorem Layout.success {R : Fin m → Prog} (a : Layout k D h R P) (hm : 1 ≤ m)
    (no : NoRise k n h χ c P) (peak : γ k ≤ P.avgOn (colourInd n χ c))
    (old : prob k m ≤ rate R (colourInd n χ c)) :
    prob k (m+1) ≤ rate (stack R P) (colourInd n χ c) := by
  have hk := a.hk
  have t := a.replace no (tops m) (Subset.refl _)
  dsimp only at t
  rw [tops_card,Nat.cast_pow,Nat.cast_ofNat,replaced_avg] at t
  have b : 0 ≤ γ k := by unfold γ; positivity
  have z := pow_le_pow_left₀ b peak (2^m)
  have c := mul_le_mul old z (pow_nonneg b _) ((prob_pos hk _).le.trans old)
  linarith [prob_step hk hm,prob_room hk a.dim]
#print axioms Layout.success
end Folk
