module

public import Erdos531FolkmanBounds.Tower3.AlignDoubling
public import Mathlib.Algebra.Order.Chebyshev

/-! Finite convolution powers and a common auxiliary law for (9). -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

open scoped Pointwise

def convolve (M Q : Law Vertex) : Law Vertex :=
  (M.bindPairs fun _ => Q).push fun p => p.1+p.2

theorem convolve_ev (M Q : Law Vertex) (f : Vertex → ℝ) :
    (convolve M Q).ev f = M.ev fun x => Q.ev fun y => f (x+y) := by
  rw [convolve,Law.push_ev]
  simp only [Law.ev,Law.bindPairs,sum_sigma,mul_sum,mul_assoc]

def iid (M : Law Vertex) : ℕ → Law Vertex
  | 0 => ⟨{0},fun _ => 1,fun _ _ => zero_le_one,by simp⟩
  | n+1 => convolve M (iid M n)

theorem iid_zero (M : Law Vertex) (f : Vertex → ℝ) : (iid M 0).ev f = f 0 := by
  simp [iid,Law.ev]

theorem iid_succ (M : Law Vertex) (n : ℕ) (f : Vertex → ℝ) :
    (iid M (n+1)).ev f = M.ev fun x => (iid M n).ev fun y => f (x+y) :=
  convolve_ev _ _ _

theorem iid_total (M : Law Vertex) (n : ℕ) : total (iid M n) = (total M)^n := by
  induction n with
  | zero => simp [total,Law.mass,iid]
  | succ n ih =>
    have h := iid_succ M n (fun _ => 1)
    simp only [Law.ev_one] at h
    rw [pow_succ',← ih]
    apply h.trans
    simpa only [one_mul,Law.ev_one,total] using M.ev_right (total (iid M n)) (fun _ => 1)

theorem iid_supp (M : Law Vertex) (n : ℕ) : (iid M n).supp ⊆ n • M.supp := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    intro v hv
    rw [succ_nsmul,add_comm]
    obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp hv
    exact add_mem_add (mem_sigma.mp m).1 (ih (mem_sigma.mp m).2)

def Reflects (M Q : Law Vertex) :=
  ∀ a ∈ M.supp, ∀ f : Vertex → ℝ, (∀ x, 0 ≤ f x) →
    M.ev f ≤ Q.ev (fun x => f (a-x))

theorem reflects_of_atoms {M Q : Law Vertex}
    (h : ∀ a ∈ M.supp, ∀ b ∈ M.supp, M.wt b ≤ atom Q (a-b)) :
    Reflects M Q := by
  intro a ha f nn
  apply le_trans _ (atom_sum Q (M.supp.image (fun b => a-b))
    (f := fun y => f (a-y)) (fun _ => nn _))
  rw [sum_image (by intro x _ y _ e; exact sub_right_inj.mp e)]
  apply sum_le_sum
  intro b hb
  rw [sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right (h a ha b hb) (nn _)

theorem Reflects.iid_le {M Q : Law Vertex} (h : Reflects M Q) (n : ℕ)
    (a : Vertex) (ha : a ∈ n • M.supp)
    (f : Vertex → ℝ) (nn : ∀ x, 0 ≤ f x) :
    (iid M n).ev f ≤ (iid Q n).ev (fun x => f (a-x)) := by
  induction n generalizing a f with
  | zero =>
    simp at ha
    simp [iid_zero,ha]
  | succ n ih =>
    rw [succ_nsmul,add_comm] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp ha
    rw [iid_succ,iid_succ]
    apply (h b hb _ (fun _ => Law.ev_nn _ fun _ _ => nn _)).trans
    apply Law.ev_mono
    intro x _
    apply (ih c hc (fun y => f (b-x+y)) (fun _ => nn _)).trans_eq
    exact Law.ev_congr _ fun y _ => congrArg f (by abel)

theorem Reflects.collision {M Q : Law Vertex} (h : Reflects M Q) (n : ℕ)
    (a b : Vertex) (ha : a ∈ n • M.supp) (hb : b ∈ n • M.supp) :
    ((total M)^n)^2 ≤ ((n • M.supp).card:ℝ) * atom (differences (iid Q n)) (a-b) := by
  let U := iid M n
  let V := iid Q n
  have point (x : Vertex) : atom U x ≤ atom V (b-x) := by
    have t := h.iid_le n b hb (fun y => flag (y=x)) (by
      intro y; unfold flag; split <;> simp)
    rw [flag_mass] at t
    apply t.trans
    rw [atom,← flag_mass]
    apply Law.ev_mono
    intro y _
    have eq : b-y = x ↔ y = b-x := by
      constructor
      · intro e; rw [← e,sub_sub_cancel]
      · intro e; rw [e,sub_sub_cancel]
    simp [eq]
  have pair : ∑ x ∈ U.supp, U.wt x ^ 2 ≤ atom (differences V) (a-b) := by
    rw [diff_atom]
    have t := h.iid_le n a ha (fun x => atom V (b-x)) (fun _ => atom_nn _ _)
    apply le_trans _ (t.trans_eq (Law.ev_congr _ fun x _ => congrArg (atom V) (by abel)))
    apply sum_le_sum
    intro x hx
    have v := point x
    rw [atom_eq U,ite_eq_left hx] at v
    rw [sq]
    exact mul_le_mul_of_nonneg_left v (U.nn _ hx)
  rw [← iid_total,show total (iid M n) = ∑ x ∈ U.supp, U.wt x by simp [U,total,Law.mass]]
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  exact mul_le_mul (by exact_mod_cast card_le_card (iid_supp M n)) pair
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

#print axioms convolve_ev
#print axioms iid_zero
#print axioms iid_succ
#print axioms iid_total
#print axioms iid_supp
#print axioms reflects_of_atoms
#print axioms Reflects.iid_le
#print axioms Reflects.collision
end Folk.Align
