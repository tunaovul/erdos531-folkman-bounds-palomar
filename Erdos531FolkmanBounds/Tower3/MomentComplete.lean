module

public import Erdos531FolkmanBounds.Tower3.MomentPerturb

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


variable {m k : ℕ} (P : Prog) (g : ℕ → ℝ)
scoped instance prog_ne (T : Prog) : NeZero T.len := ⟨T.hl.ne'⟩

def profile (P : Prog) (g : ℕ → ℝ) (z : ZMod P.len) := g (P.atIndex z.val)
def top (P : Prog) (g : ℕ → ℝ) (x : Fin m → ℕ) :=
  P.avgOn fun t => ∏ S : Subsets m, g (t + P.step * ∑ i ∈ S, x i)

theorem profile_colour (h : ∀ i, 0 ≤ g i ∧ g i ≤ 1) : Colour (profile P g) := fun _ => h _

theorem profile_mean : cycMean (profile P g) = P.avgOn g := by
  rw [cyc_range]
  exact avg_congr fun i hi => by rw [profile,ZMod.val_natCast_of_lt (mem_range.mp hi)]

theorem top_nn (h : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (x : Fin m → ℕ) : 0 ≤ top P g x :=
  le_avg P.nonempty fun _ _ => prod_nonneg fun _ _ => (h _).1

theorem top_bound (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (x : Fin m → ℕ)
    (small : ∀ i, (x i:ℝ) ≤ eta k*P.len) :
    W (profile P g) (liftN x) ≤ top P g x + m*eta k := by
  let r := ∑ i, x i
  have fit : (r:ℝ) ≤ m*(eta k*P.len) := by
    unfold r
    rw [Nat.cast_sum]
    apply (sum_le_sum fun i _ => small i).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold W faceMean top Prog.avgOn
  rw [cyc_range]
  apply (edges P.len 0 r _ _
    (fun i _ => ((profile_colour P g hg).vertices _ _).2)
    (fun i _ => prod_nonneg fun _ _ => (hg _).1) ?_).trans
  · apply add_le_add le_rfl
    have p := P.hl
    rw [Nat.cast_zero,zero_add,div_le_iff₀ (by positivity),mul_assoc]
    exact fit
  intro j _ hj
  apply le_of_eq
  apply prod_congr rfl
  intro s _
  have l : ∑ i ∈ s, x i ≤ r := sum_le_sum_of_subset (subset_univ _)
  simp only [profile,liftN,Int.cast_natCast,← Nat.cast_sum,← Nat.cast_add,
    ZMod.val_natCast_of_lt (by omega : j + ∑ i ∈ s, x i < P.len)]
  rw [Prog.atIndex,Prog.atIndex,mul_add,add_assoc]

theorem split_prod (x : Fin m → ℕ) (t : ℕ) :
    sumsProd g (Fin.snoc (α := fun _ => ℕ) x t) =
    sumsProd g x * ∏ s : Subsets m, g (t + ∑ i ∈ s, x i) := by
  have l (s : Subsets m) : Fin.last m ∉ s.image Fin.castSucc := by simp
  rw [sumsProd,systemProd,prod_split_last]
  simp only [payload,notMem_empty,ite_false,Finset.image_eq_empty,insert_ne_empty,
    sum_insert (l _),sum_image (Fin.castSucc_injective m).injOn,
    Fin.snoc_castSucc,Fin.snoc_last,sumsProd,systemProd]

theorem rate_stack (R : Fin m → Prog) :
    Folk.rate (stack (grow R P.hd) P) g =
      joint R (fun x => sumsProd g (fun i => P.step*x i) * top P g x) := by
  rw [Folk.rate,joint_stack]
  unfold joint
  have e (i : Fin m) (x : Fin m → ℕ) : values (grow R P.hd) x i = P.step*values R x i :=
    Prog.scale_at _ _ _
  change avg (domain R) _ = _
  apply avg_congr
  intro x _
  dsimp only [top,Prog.avgOn]
  simp only [split_prod,avg_mul,show values (grow R P.hd) x =
    (fun i => P.step*values R x i) from funext fun i => e i x,← mul_sum]

theorem rate_lower (R : Fin m → Prog) :
    Folk.rate (grow R P.hd) g = joint R
      (fun x => sumsProd g (fun i => P.step*x i)) := by
  unfold Folk.rate joint
  change avg (domain R) _ = _
  apply avg_congr
  intro x _
  exact congrArg (sumsProd g) (funext fun _ => Prog.scale_at _ _ _)

#print axioms profile_colour
#print axioms profile_mean
#print axioms top_nn
#print axioms top_bound
#print axioms split_prod
#print axioms rate_stack
#print axioms rate_lower
end Folk.Moment
