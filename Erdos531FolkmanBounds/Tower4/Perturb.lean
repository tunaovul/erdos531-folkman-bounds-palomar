module

public import Erdos531FolkmanBounds.Tower4.ProgressionAvg

/-! REPORT7 §7 line 348. Independent perturbations with common
spacing D on heterogeneous nested progressions. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {m h D : ℕ} {ε : ℝ}

theorem joint_lower (P : Fin m → Prog) (f : (Fin m → ℕ) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (z : Fin m → ℕ) (div : ∀ i, (P i).step ∣ z i)
    (cost : ∀ i, (z i:ℝ) ≤ ε * (P i).vol) :
    joint P (fun x => f (x+z)) ≤ joint P f + m*(2*ε) := by
  induction m with
  | zero =>
    rw [joint_zero,joint_zero,Nat.cast_zero,zero_mul,add_zero]
    exact le_of_eq (congrArg f (Subsingleton.elim _ _))
  | succ m ih =>
    let Q (i : Fin m) := P i.castSucc
    let A := P (Fin.last m)
    let g (y : Fin m → ℕ) := A.avgOn fun t => f (Fin.snoc y t)
    have hg (y) : |g y| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_avg A.nonempty fun i _ => (abs_le.mp (hf _)).1,
        avg_le A.nonempty fun i _ => (abs_le.mp (hf _)).2⟩
    let w (i : Fin m) := z i.castSucc
    have a := ih Q g hg w (fun i => div _) (fun i => cost _)
    have e (y : Fin m → ℕ) (t : ℕ) :
        (Fin.snoc (α := fun _ => ℕ) y t : Fin (m+1) → ℕ) + z =
          Fin.snoc (y+w) (t+z (Fin.last m)) := by
      funext i
      cases i using Fin.lastCases <;> simp [w]

    rw [joint_snoc,joint_snoc]
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    apply le_trans _ (add_le_add a le_rfl)
    apply avg_loss (domain_nonempty Q)
    intro x _
    simp only [e]
    have t := A.translate (fun t => f (Fin.snoc (values Q x + w) t))
      (fun _ => hf _) (div _) (cost _)
    exact sub_le_iff_le_add'.mp (abs_le.mp t).2

def perturb (D h : ℕ) (f : (Fin m → ℕ) → ℝ) (x : Fin m → ℕ) :=
  avg (cart (Icc 1 h) m) fun t => f (x + fun i => D*t i)

theorem pert_positive (m : ℕ) (hh : 0 < h) : (cart (Icc 1 h) m).Nonempty :=
  ⟨fun _ => 1,Fintype.mem_piFinset.mpr fun _ => mem_Icc.mpr ⟨le_rfl,hh⟩⟩

theorem perturb_le (P : Fin m → Prog) (f : (Fin m → ℕ) → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hh : 0 < h) (div : ∀ i, (P i).step ∣ D)
    (cost : ∀ i, (D:ℝ)*h ≤ ε*(P i).vol) :
    joint P (perturb D h f) ≤ joint P f + m*(2*ε) := by
  unfold joint perturb
  rw [avg_swap]
  apply avg_le (pert_positive m hh)
  intro t ht
  apply joint_lower P f hf (fun i => D*t i) (fun i => dvd_mul_of_dvd_left (div i) _)
  intro i
  exact (by exact_mod_cast (Nat.mul_le_mul_left D
    (mem_Icc.mp (Fintype.mem_piFinset.mp ht i)).2) : (↑(D*t i:ℕ):ℝ) ≤ D*(h:ℝ)).trans (cost i)
#print axioms perturb_le
end Folk
