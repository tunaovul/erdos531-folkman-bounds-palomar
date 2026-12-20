module

public import Erdos531FolkmanBounds.Tower3.AlignFortyEight

/-! The nested difference law in (9) is the difference of two sums of 24
independent samples. Couple the bounded grid perturbations to the true draws. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {H : ℕ} {M Q : Law Vertex} {R : ℝ}

def Same (M Q : Law Vertex) := ∀ f : Vertex → ℝ, M.ev f = Q.ev f

theorem Same.diff (eq : Same M Q) : Same (differences M) (differences Q) := by
  intro f
  rw [differences_ev,differences_ev,eq]
  exact Law.ev_congr _ fun x _ => eq _

theorem iid_add (Q : Law Vertex) (m n : ℕ) (f : Vertex → ℝ) :
    (iid Q (m+n)).ev f = (iid Q m).ev fun a => (iid Q n).ev fun b => f (a+b) := by
  induction m generalizing f with
  | zero => simp [iid_zero]
  | succ m ih =>
    rw [Nat.succ_add,iid_succ,iid_succ]
    apply Law.ev_congr
    intro x _
    rw [ih]
    simp only [add_assoc]

theorem iid_diff (Q : Law Vertex) (n : ℕ) :
    Same (iid (differences Q) n) (differences (iid Q n)) := by
  induction n with
  | zero =>
    intro f
    simp only [differences_ev,iid_zero,sub_zero]
  | succ n ih =>
    intro f
    rw [iid_succ,differences_ev,differences_ev,iid_succ]
    apply Law.ev_congr
    intro x _
    unfold Same at ih
    simp_rw [ih,differences_ev,iid_succ]
    rw [Law.ev_comm Q (iid Q n)]
    apply Law.ev_congr
    intro a _
    apply Law.ev_congr
    intro y _
    exact Law.ev_congr _ fun b _ => congrArg f (by abel)

theorem double_diff (Q : Law Vertex) (n : ℕ) :
    Same (differences (differences (iid Q n))) (differences (iid Q (n+n))) := by
  intro f
  simp_rw [differences_ev,iid_add]
  apply Law.ev_congr
  intro a _
  have b (x : Vertex) :
      (iid Q n).ev (fun y => (iid Q n).ev fun z => f (a-x-(y-z))) =
      (iid Q n).ev (fun z => (iid Q n).ev fun y => f (a-x-(y-z))) := Law.ev_comm _ _ _
  simp_rw [b]
  rw [Law.ev_comm]
  exact Law.ev_congr _ fun _ _ => Law.ev_congr _ fun _ _ =>
    Law.ev_congr _ fun _ _ => congrArg f (by abel)

theorem cluster_eq (Q : Law Vertex) : Same (cluster Q) (differences (iid Q 24)) := by
  intro f
  unfold cluster
  rw [(iid_diff (differences Q) 6).diff, (iid_diff Q 6).diff.diff,
      (double_diff Q 6).diff, double_diff Q (6+6)]

def Coupled (H : ℕ) (R : ℝ) (M Q : Law Vertex) :=
  ∀ f g : Vertex → ℝ, (∀ v, 0 ≤ g v) → (∀ v w, Near H R v w → f w ≤ g v) →
    Q.ev f ≤ M.ev g

theorem noise_coupled (hh : 0 < H) (L : ℕ) (M : Law Vertex) :
    Coupled H (L+1) M (blurred M H L) := by
  intro f g nn h
  rw [blurred_ev]
  exact M.ev_mono fun v _ => Law.sum_le _ (nn v) fun j hj =>
    h v _ ⟨rfl,perturb_dist hh v j hj⟩

theorem Coupled.diff (h : Coupled H R M Q) :
    Coupled H (R+R) (differences M) (differences Q) := by
  intro f g nn le
  rw [differences_ev,differences_ev]
  apply h _ _ (fun _ => Law.ev_nn _ fun _ _ => nn _)
  intro a b hab
  exact h _ _ (fun _ => nn _) fun _ _ hxy => le _ _ (hab.sub hxy)

theorem Coupled.sum (h : Coupled H R M Q) (n : ℕ) :
    Coupled H (n*R) (iid M n) (iid Q n) := by
  induction n with
  | zero =>
    intro f g nn le
    rw [iid_zero,iid_zero]
    exact le _ _ ⟨rfl,by simp⟩
  | succ n ih =>
    intro f g nn le
    rw [iid_succ,iid_succ]
    apply h _ _ (fun _ => Law.ev_nn _ fun _ _ => nn _)
    intro a b hab
    rw [Nat.cast_succ,add_mul,one_mul,add_comm] at le
    exact ih _ _ (fun _ => nn _) fun _ _ hxy => le _ _ (hab.add hxy)

theorem cluster_transfer (hh : 0 < H) (L : ℕ) (M : Law Vertex)
    {v d : Vertex} (h : Near H 6 v d) :
    atom (cluster (blurred M H L)) d ≤
      (differences (iid M 24)).mass (fun u => Near H (6+48*(L+1)) v u) := by
  rw [atom,← flag_mass,← flag_mass,cluster_eq]
  apply ((noise_coupled hh L M).sum 24).diff _ _ (fun _ => by unfold flag; split <;> simp)
  intro x y hxy
  by_cases e : y = d
  · subst y
    have a : Near H (6+48*(L+1)) v x := by
      refine ⟨h.1.trans hxy.1.symm,?_⟩
      have t := norm_sub_le (v.2-d.2) (x.2-d.2)
      rw [sub_sub_sub_cancel_right] at t
      have w := hxy.2
      push_cast at w
      linarith only [h.2,w,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg H)]
    simp [flag,a]
  simp only [flag,ite_eq_right e]
  split <;> simp

#print axioms Same.diff
#print axioms iid_add
#print axioms iid_diff
#print axioms double_diff
#print axioms cluster_eq
#print axioms noise_coupled
#print axioms Coupled.diff
#print axioms Coupled.sum
#print axioms cluster_transfer
end Folk.Align
