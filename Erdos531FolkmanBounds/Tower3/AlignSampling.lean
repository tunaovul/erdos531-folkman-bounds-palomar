module

public import Erdos531FolkmanBounds.Tower3.AlignOutput

/-! Probability of missing a piece. The family of visibility predicates
is allowed to vary with the entire old vertical index. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {V J : ℕ}

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> simp [flag,h]

theorem av_right (N : ℕ) (f : ℤ → ℝ) (c : ℝ) :
    av N (fun i => f i * c) = av N f * c := by
  simp [av,sum_mul,mul_assoc]

theorem avoid (V : ℕ) (p : ℤ → Prop) (J : ℕ) :
    vecAv V (fun r : Tup J => flag (∀ t, ¬p (r t))) = (av V fun i => flag (¬p i))^J := by
  induction J with
  | zero => simp [vec_zero,flag]
  | succ J ih =>
    rw [vec_join]
    have a (i : ℤ) (r : Tup J) : flag (∀ t, ¬ p (join i r t)) =
        flag (¬ p i) * flag (∀ t, ¬p (r t)) := by
      rw [Fin.forall_fin_succ,flag_and]
      simp
    have b (i : ℤ) : vecAv V (fun r : Tup J => flag (¬ p i) * flag (∀ t, ¬p (r t))) =
        flag (¬ p i) * vecAv V (fun r : Tup J => flag (∀ t, ¬p (r t))) := by
      simp only [vecAv,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [a,b,ih,av_right,pow_succ']

theorem miss_scalar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (tot : p + q = 1) (J : ℕ) :
    p * q^J ≤ 1 / (J+1) := by
  have aux : (1 + J*p)*q^J ≤ 1 := by
    induction J with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [pow_succ',← mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq n)
      rw [show q = 1-p by linarith]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p)]
  rw [le_div_iff₀ (by positivity),mul_comm,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by linarith : ((J:ℝ)+1)*p ≤ 1 + J*p)
    (pow_nonneg hq _)).trans aux

theorem miss_one (hv : 0 < V) (p : ℤ → Prop) (J : ℕ) :
    (vecAv V fun r : Tup J => av V fun i => flag (p i ∧ ∀ t, ¬p (r t))) ≤
      1 / (J+1 : ℝ) := by
  rw [← vec_swap]
  have b (i : ℤ) : vecAv V (fun r : Tup J => flag (p i ∧ ∀ t, ¬p (r t))) =
      flag (p i) * (av V fun j => flag (¬ p j))^J := by
    rw [← avoid]
    simp only [flag_and,vecAv,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [b,av_right]
  apply miss_scalar
  · exact av_nn fun _ _ => by unfold flag; split <;> simp
  · exact av_nn fun _ _ => by unfold flag; split <;> simp
  have a (i) : flag (p i) + flag (¬p i) = 1 := by by_cases h : p i <;> simp [flag,h]
  rw [← av_add]
  simp only [a,av_const hv]

theorem vec_comm {a b : ℕ} (V L : ℕ) (f : Tup a → Tup b → ℝ) :
    vecAv V (fun i => vecAv L (f i)) = vecAv L (fun j => vecAv V (fun i => f i j)) := by
  simp only [vecAv,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem miss_many {α : Type} (hv : 0 < V) (S : Finset α) (p : α → ℤ → Prop) (J : ℕ) :
    (vecAv V fun r : Tup J => av V fun i =>
      flag (∃ b ∈ S, p b i ∧ ∀ t, ¬p b (r t))) ≤ (S.card : ℝ)/(J+1) := by
  let B (b : α) (r : Tup J) (i : ℤ) := flag (p b i ∧ ∀ t, ¬p b (r t))
  have major (r : Tup J) (i : ℤ) :
      flag (∃ b ∈ S, p b i ∧ ∀ t, ¬p b (r t)) ≤ ∑ b ∈ S, B b r i := by
    have nn (b) (_ : b ∈ S) : 0 ≤ B b r i := by unfold B flag; split <;> simp
    unfold flag
    split
    · next h =>
      obtain ⟨b,hb,h⟩ := h
      apply le_trans _ (single_le_sum nn hb)
      simp [B,flag,h]
    exact sum_nonneg nn
  apply (vec_mono fun r => av_mono fun i _ => major r i).trans
  have eq : (vecAv V fun r => av V fun i => ∑ b ∈ S, B b r i) =
      ∑ b ∈ S, vecAv V fun r => av V (B b r) := by
    simp only [av,vecAv,smul_sum]
    rw [sum_comm (s := S)]
    congr 1
    funext r
    rw [sum_comm]
  rw [eq]
  exact (sum_le_sum (s := S) fun b _ => miss_one hv (p b) J).trans_eq (by
    rw [sum_const,nsmul_eq_mul,mul_one_div])

namespace Frame
variable {m k J H D D' : ℕ} {ι : Type} {τ δ ε : ℝ} (e : Frame m)

theorem sampling [Fintype ι] {P : ℕ} (F : ι → Test k (m+1)) (A : Pieces ι m)
    (bound : ∀ y, ∑ j, (A y j).card ≤ P) (δ : ℝ) (J : ℕ) :
    (vecAv e.V fun r : Tup J => e.spill F A δ r) ≤ (P : ℝ)/(J+1) := by
  unfold spill
  rw [vec_comm]
  apply le_trans _ (vec_const m e.vert ((P : ℝ)/(J+1))).le
  apply vec_mono
  intro n
  let S := univ.sigma (A (e.y n))
  let p (b : Σ _ : ι, Set Vertex) (i : ℤ) := e.see (F b.1) δ b.2 i n
  have eq (r : Tup J) (i : ℤ) : e.Miss F A δ r i n ↔
      ∃ b ∈ S, p b i ∧ ∀ t, ¬p b (r t) := by
    simp only [S,mem_sigma,mem_univ,true_and,p,Miss,Sigma.exists]
  simp only [eq]
  apply (miss_many e.horiz S p J).trans
  have size : S.card ≤ P := by rw [show S = _ from rfl,card_sigma]; exact bound _
  exact div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)

#print axioms flag_and
#print axioms av_right
#print axioms avoid
#print axioms miss_scalar
#print axioms miss_one
#print axioms vec_comm
#print axioms miss_many
#print axioms sampling
end Frame
end Folk.Align
