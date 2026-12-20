module

public import Erdos531FolkmanBounds.Tower4.Spectrum

/-! REPORT7 §3.2 line 133 and §3.3 line 175.
Compare a constrained tuple of vertices to the free-slot spectral law. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

theorem Restricted.point {W : Plane} {N L : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) (eq : shrink N r 1000 = L)
    (z : Vertex) (hz : z ∈ P.supp) (pos : 0 < P.wt z) :
    z.1 ∈ box L ∧ z.2 ∈ (W.μ z.1).supp ∧ P.wt z ≤ D L z.1 * (W.μ z.1).wt z.2 := by
  obtain ⟨x,y⟩ := z
  have t := res.dom hn (fun w => w = (x,y))
  have left : P.mass (fun w => w = (x,y)) = P.wt (x,y) := by
    unfold Law.mass
    rw [sum_eq_single_of_mem (x,y) hz]
    · exact ite_eq_left rfl
    exact fun z _ ne => ite_eq_right ne
  rw [left,eq,av] at t
  have single (j : ℤ) : (W.μ j).mass (fun a => (j,a) = (x,y)) =
      if j = x then (if y ∈ (W.μ x).supp then (W.μ x).wt y else 0) else 0 := by
    by_cases e : j = x
    · subst j; simp [Law.mass]
    simp [Law.mass,e]
  simp only [single,smul_eq_mul,mul_ite,mul_zero] at t
  rw [sum_ite_eq'] at t
  by_cases mx : x ∈ box L
  · by_cases my : y ∈ (W.μ x).supp
    · exact ⟨mx,my,by simpa [mx,my] using t⟩
    simp [mx,my] at t
    exact (pos.not_ge t).elim
  simp [mx] at t
  exact (pos.not_ge t).elim

def encode {n : ℕ} (z : Fin (n+1) → Vertex) : Sample n :=
  ⟨fun i => (z i.castSucc).1,fun i => (z i).2⟩

theorem recover {n : ℕ} (hn : 0 < n) {b : ℤ} {z : Fin (n+1) → Vertex}
    (h : (signedSum z).1 = b) (i : Fin (n+1)) :
    extendX b (encode z).1 i = (z i).1 := by
  induction i using Fin.lastCases with
  | cast i => simp [extendX,encode]
  | last =>
    have neg : sign (n+1) n = -1 := by unfold sign; split <;> omega
    rw [signedSum,Fin.sum_univ_castSucc] at h
    simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,Fin.val_last,neg,
      neg_one_smul,Prod.fst_neg,Fin.val_castSucc,smul_eq_mul] at h
    simp only [extendX,Fin.snoc_last,encode]
    omega

theorem freq_encode {n : ℕ} (z : Fin (n+1) → Vertex) :
    freq (encode z) = (signedSum z).2 := by
  simp [freq,encode,signedSum,Prod.snd_sum]

theorem encode_mem {W : Plane} {N L n : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) (hl : L ≤ N) (eq : shrink N r 1000 = L)
    (hn' : 0 < n) {b : ℤ} (z : Fin (n+1) → Vertex) (h : (signedSum z).1 = b)
    (mem : z ∈ tuples P (n+1)) (pos : ∀ i, 0 < P.wt (z i)) :
    encode z ∈ (samples W hn n b).supp := by
  have t (i) := res.point hn eq _ (Fintype.mem_piFinset.mp mem i) (pos i)
  apply mem_sigma.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    have v := (t i.castSucc).1
    simp only [encode,box,mem_Icc] at v ⊢
    omega
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [recover hn' h]
  exact (t i).2.1

theorem encode_cost {W : Plane} {N L n : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) (hl : 0 < L) (eq : shrink N r 1000 = L)
    {C : ℝ} (comp : ∀ x ∈ box L, D L x ≤ C * D N x) (hn' : 0 < n)
    {b : ℤ} (z : Fin (n+1) → Vertex) (h : (signedSum z).1 = b)
    (mem : z ∈ tuples P (n+1)) (pos : ∀ i, 0 < P.wt (z i)) :
    (L:ℝ) * (∏ i, P.wt (z i)) ≤ C^n * (samples W hn n b).wt (encode z) := by
  have t (i) := res.point hn eq _ (Fintype.mem_piFinset.mp mem i) (pos i)
  let d i := D L (z i).1
  let m i := (W.μ (z i).1).wt (z i).2
  have h₁ : (∏ i, P.wt (z i)) ≤ (∏ i, d i) * ∏ i, m i := by
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => (pos i).le) (fun i _ => (t i).2.2)
  have h₂ : (L:ℝ) * (∏ i, d i) ≤ C^n * xwt N (encode z).1 := by
    have last : (L:ℝ) * d (Fin.last n) ≤ 1 := by
      have hL : (0:ℝ) < L := by exact_mod_cast hl
      simpa [hL.ne'] using mul_le_mul_of_nonneg_left (D_le hl (z (Fin.last n)).1) hL.le
    rw [Fin.prod_univ_castSucc,mul_left_comm]
    apply (mul_le_of_le_one_right (prod_nonneg fun _ _ => D_nn _ _) last).trans
    have u := prod_le_prod₀ (s := univ) (fun i _ => D_nn L (z (Fin.castSucc i)).1)
      (fun i _ => comp _ (t i.castSucc).1)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at u
    exact u
  have h₃ : ywt W b (encode z).1 (encode z).2 = ∏ i, m i := by
    apply prod_congr rfl
    intro i _
    rw [recover hn' h]
    rfl
  change _ ≤ C^n * (xwt N (encode z).1 * ywt W b (encode z).1 (encode z).2)
  rw [h₃,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg L)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (prod_nonneg fun i _ => (W.μ _).nn _ (t i).2.1)

def live {m : ℕ} (P : Law Vertex) (p : Vertex → Prop) :=
  (tuples P m).filter fun z => p (signedSum z) ∧ ∀ i, 0 < P.wt (z i)

theorem config_live (P : Law Vertex) (m : ℕ) (p : Vertex → Prop) :
    config P m p = ∑ z ∈ live (m := m) P p, ∏ i, P.wt (z i) := by
  rw [config,live,sum_filter]
  apply sum_congr rfl
  intro z hz
  by_cases g : ∀ i, 0 < P.wt (z i)
  · simp [g]
  push Not at g
  obtain ⟨i,hi⟩ := g
  have e : P.wt (z i) = 0 := hi.antisymm (P.nn _ (Fintype.mem_piFinset.mp hz i))
  have t : ∏ j, P.wt (z j) = 0 := prod_eq_zero (mem_univ i) e
  simp [t]

theorem mem_live {m : ℕ} {P : Law Vertex} {p : Vertex → Prop} {z : Fin m → Vertex}
    (h : z ∈ live P p) :
    z ∈ tuples P m ∧ p (signedSum z) ∧ ∀ i, 0 < P.wt (z i) := mem_filter.mp h

theorem transfer {W : Plane} {N L n : ℕ} {r : ℝ} {P : Law Vertex}
    (res : Restricted W N r P) (hn : 0 < N) (hl : 0 < L) (le : L ≤ N)
    (eq : shrink N r 1000 = L) {C : ℝ} (hc : 0 ≤ C)
    (comp : ∀ x ∈ box L, D L x ≤ C * D N x) (hn' : 0 < n)
    (b : ℤ) (p : Tor → Prop) :
    (L:ℝ) * config P (n+1) (fun z => z.1 = b ∧ p z.2) ≤
      C^n * (blockLaw W hn n b).mass p := by
  let S := live (m := n+1) P (fun z => z.1 = b ∧ p z.2)
  let μ := samples W hn n b
  have good {z} (h : z ∈ S) : (signedSum z).1 = b := (mem_live h).2.1.1
  have inj : Set.InjOn encode (S : Set (Fin (n+1) → Vertex)) := by
    intro z hz w hw e
    funext i
    exact Prod.ext (by rw [← recover hn' (good hz),← recover hn' (good hw),e])
      (congrArg (fun s : Sample n => s.2 i) e)
  have sub : S.image encode ⊆ μ.supp.filter (fun s => p (freq s)) := by
    intro s ms
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ms
    obtain ⟨m,⟨h,g⟩,pos⟩ := mem_live hz
    exact mem_filter.mpr ⟨encode_mem res hn le eq hn' z h m pos,by rw [freq_encode]; exact g⟩
  rw [config_live,blockLaw,Law.push_mass,Law.mass,← sum_filter]
  calc
    _ ≤ C^n * ∑ z ∈ S, μ.wt (encode z) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro z hz
      obtain ⟨m,⟨h,-⟩,pos⟩ := mem_live hz
      exact encode_cost res hn hl eq comp hn' z h m pos
    _ ≤ _ := by
      rw [← sum_image inj]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun s hs _ => μ.nn s (mem_filter.mp hs).1)) (pow_nonneg hc _)
#print axioms transfer
end Folk
