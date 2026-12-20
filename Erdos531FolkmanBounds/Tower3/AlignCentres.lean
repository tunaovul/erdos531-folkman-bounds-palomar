module

public import Erdos531FolkmanBounds.Tower3.AlignRecurrence

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {ι : Type} {H W k s : ℕ}

def Separated (μ : Law Tor) (H W : ℕ) (S : Finset Tor) : Prop :=
  (∀ b ∈ S, heavy μ H (tol W) b) ∧
    ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 2/(H:ℝ) < ‖b-c‖

theorem Separated.size {μ : Law Tor} {S : Finset Tor} (h : Separated μ H W S)
    (hw : 0 < W) : S.card ≤ W := by
  have a := sum_le_sum h.1
  rw [sum_const,nsmul_eq_mul] at a
  simp only [Law.mass] at a
  rw [sum_comm] at a
  have bound : (S.card:ℝ)*tol W ≤ 1 := by
    apply a.trans
    apply le_trans _ μ.total
    apply sum_le_sum
    intro x hx
    by_cases p : ∃ b ∈ S, ‖x-b‖ ≤ 1/(H:ℝ)
    · obtain ⟨b,hb,d⟩ := p
      rw [sum_eq_single_of_mem b hb,ite_eq_left d]
      intro c hc ne
      apply ite_eq_right
      intro e
      apply (h.2 c hc b hb ne).not_ge
      calc
        _ = ‖(x-b)-(x-c)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add d e).trans_eq (by
          rw [← add_div,one_add_one_eq_two]))
    push Not at p
    rw [sum_eq_zero fun b hb => ite_eq_right (p b hb).not_ge]
    exact μ.nn x hx
  rw [tol,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at bound
  exact_mod_cast bound

theorem centres (μ : Law Tor) (H : ℕ) (hw : 0 < W) :
    ∃ S : Finset Tor, S.card ≤ W ∧ ∀ z, heavy μ H (tol W) z →
      ∃ b ∈ S, ‖z-b‖ ≤ 2/(H:ℝ) := by
  by_contra! miss
  have many (n : ℕ) : ∃ S : Finset Tor, Separated μ H W S ∧ S.card = n := by
    induction n with
    | zero => exact ⟨∅,by simp [Separated],rfl⟩
    | succ n ih =>
      obtain ⟨S,h,eq⟩ := ih
      obtain ⟨z,hz,far⟩ := miss S (h.size hw)
      have nz : z ∉ S := fun m => by
        have f := far z m
        rw [sub_self,norm_zero] at f
        exact (by positivity : (0:ℝ) ≤ 2/H).not_gt f
      refine ⟨insert z S,⟨?_,?_⟩,by rw [card_insert_of_notMem nz,eq]⟩
      · intro b hb
        rcases mem_insert.mp hb with rfl|g
        · exact hz
        exact h.1 b g
      intro b hb c hc ne
      rcases mem_insert.mp hb with rfl|g <;> rcases mem_insert.mp hc with rfl|f
      · exact (ne rfl).elim
      · exact far c f
      · rw [norm_sub_rev]; exact far b g
      exact h.2 b g c f ne
  obtain ⟨S,h,e⟩ := many (W+1)
  have := h.size hw
  omega

theorem list_recur [Fintype ι] (F : ι → Test k 0) (S : ι → Finset Tor)
    (size : ∀ i, (S i).card ≤ W) (count : Fintype.card ι ≤ s)
    {U R : ℕ} (hu : 100 ≤ U) (ku : k ≤ U) (eu : 64^k ≤ U)
    (su : s*W ≤ U) (ur : U ≤ R) :
    ∃ q : ℕ, 0 < q ∧ q ≤ R^((U^8)^k) ∧
      ∀ i, ∀ b ∈ S i, ‖q^(F i).a • b‖ ≤ 1/(R:ℝ) := by
  let P := (i : ι) × ↥(S i)
  have dim : Fintype.card P ≤ U := by
    simp only [P,Fintype.card_sigma,Fintype.card_coe]
    apply (sum_le_sum (fun i _ => size i)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ count).trans su
  obtain ⟨q,p,l,v⟩ := Rec.mixed hu ur dim k ku eu
    (fun t : P => t.2.val) (fun t => (F t.1).a)
    (fun t => (F t.1).apos) (fun t => by simpa using (F t.1).budget)
  exact ⟨q,p,l,fun i b h => v ⟨i,b,h⟩⟩

#print axioms Separated.size
#print axioms centres
#print axioms list_recur
end Folk.Align
