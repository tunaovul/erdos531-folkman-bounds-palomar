module

public import Erdos531FolkmanBounds.Tower4.Triangle

/-! Explicit spectrum of the block with horizontal sum b. The sign of the
last slot must be negative, as in REPORT7 §3, lines 78 and 89–94. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk

def Law.push {α β : Type} [DecidableEq β] (μ : Law α) (f : α → β) : Law β where
  supp := μ.supp.image f
  wt y := ∑ x ∈ μ.supp with f x = y, μ.wt x
  nn _ _ := sum_nonneg fun _ h => μ.nn _ (mem_filter.mp h).1
  total := by
    rw [sum_fiberwise_of_maps_to (g := f) (fun x hx => mem_image_of_mem f hx)]
    exact μ.total

theorem Law.push_mass {α β : Type} [DecidableEq β] (μ : Law α) (f : α → β) (p : β → Prop) :
    (μ.push f).mass p = μ.mass (fun x => p (f x)) := by
  unfold Law.mass
  rw [← sum_fiberwise_of_maps_to (s := μ.supp) (t := μ.supp.image f) (g := f)
    (fun x hx => mem_image_of_mem f hx) (fun x => if p (f x) then μ.wt x else 0)]
  apply sum_congr rfl
  intro y _
  by_cases h : p y
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro x hx
    rw [ite_eq_left (by rw [(mem_filter.mp hx).2]; exact h)]
  rw [ite_eq_right h]
  exact (sum_eq_zero fun x hx => ite_eq_right (by rw [(mem_filter.mp hx).2]; exact h)).symm

theorem Law.push_sum {α : Type} (μ : Law α) (f : α → Tor) (g : Tor → ℂ) :
    (∑ y ∈ (μ.push f).supp, (μ.push f).wt y • g y) =
      ∑ x ∈ μ.supp, μ.wt x • g (f x) := by
  rw [← sum_fiberwise_of_maps_to (s := μ.supp) (t := μ.supp.image f) (g := f)
    (fun x hx => mem_image_of_mem f hx) (fun x => μ.wt x • g (f x))]
  unfold push
  dsimp only
  apply sum_congr rfl
  intro y _
  rw [sum_smul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

abbrev Sample (n : ℕ) := (_x : Fin n → ℤ) × (Fin (n+1) → Tor)
def extendX {n : ℕ} (b : ℤ) (x : Fin n → ℤ) : Fin (n+1) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) x ((∑ i : Fin n, sign (n+1) i * x i) - b)
def xs (N n : ℕ) := Fintype.piFinset fun _ : Fin n => box N
def ys {n : ℕ} (W : Plane) (b : ℤ) (x : Fin n → ℤ) :=
  Fintype.piFinset fun i : Fin (n+1) => (W.μ (extendX b x i)).supp
def xwt {n : ℕ} (N : ℕ) (x : Fin n → ℤ) := ∏ i, D N (x i)
def ywt {n : ℕ} (W : Plane) (b : ℤ) (x : Fin n → ℤ) (y : Fin (n+1) → Tor) :=
  ∏ i, (W.μ (extendX b x i)).wt (y i)
def freq {n : ℕ} (s : Sample n) := ∑ i : Fin (n+1), sign (n+1) i • s.2 i

theorem sum_xwt {N : ℕ} (hn : 0 < N) (n : ℕ) :
    ∑ x ∈ xs N n, xwt N x = 1 := by
  rw [show (∑ x ∈ xs N n, xwt N x) = ∏ _i : Fin n, ∑ j ∈ box N, D N j from
    (prod_univ_sum (fun _ : Fin n => box N) (fun _ => D N)).symm]
  simp [D_total hn]
theorem sum_ywt {n : ℕ} (W : Plane) (b : ℤ) (x : Fin n → ℤ) :
    ∑ y ∈ ys W b x, ywt W b x y ≤ 1 := by
  let μ := fun i => W.μ (extendX b x i)
  rw [show (∑ y ∈ ys W b x, ywt W b x y) =
      ∏ i, ∑ j ∈ (μ i).supp, (μ i).wt j from
    (prod_univ_sum (fun i => (μ i).supp) (fun i => (μ i).wt)).symm]
  exact prod_le_one₀ (fun i _ => sum_nonneg (μ i).nn) (fun i _ => (μ i).total)

def samples (W : Plane) {N : ℕ} (hn : 0 < N) (n : ℕ) (b : ℤ) : Law (Sample n) where
  supp := (xs N n).sigma (ys W b)
  wt s := xwt N s.1 * ywt W b s.1 s.2
  nn s hs := mul_nonneg (prod_nonneg fun _ _ => D_nn _ _)
    (prod_nonneg fun i _ => (W.μ _).nn _ (Fintype.mem_piFinset.mp (mem_sigma.mp hs).2 i))
  total := by
    rw [sum_sigma]
    apply le_trans _ (sum_xwt hn n).le
    apply sum_le_sum
    intro x _
    dsimp only
    rw [← mul_sum]
    exact mul_le_of_le_one_right (prod_nonneg fun _ _ => D_nn _ _) (sum_ywt W b x)

def blockLaw (W : Plane) {N : ℕ} (hn : 0 < N) (n : ℕ) (b : ℤ) :=
  (samples W hn n b).push freq

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_add (x y : Tor) : phase (x+y) = phase x * phase y := by
  simp [phase,AddCircle.toCircle_add]
theorem phase_sum {ι : Type} (s : Finset ι) (f : ι → Tor) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

theorem block_expand {n : ℕ} (W : Plane) (b t : ℤ) (x : Fin n → ℤ) :
    (∏ i, W.W (extendX b x i) (sign (n+1) i * t)) =
    ∑ y ∈ ys W b x, ywt W b x y • phase (t • freq (n := n) ⟨x,y⟩) := by
  have hh (j : ℤ) (u : ℤ) : W.W j u = ∑ a ∈ (W.μ j).supp, (W.μ j).wt a • phase (u • a) :=
    W.rows j u
  simp only [hh]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro y _
  simp only [freq,smul_sum,phase_sum,Complex.real_smul,prod_mul_distrib,
    ywt,Complex.ofReal_prod]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← mul_smul,mul_comm t]

theorem block_spectrum (W : Plane) {N n : ℕ} (hn : 0 < N) (hn' : 0 < n) (b : ℤ) :
    spectrum (blockLaw W hn n b) (W.C N (n+1) b) := by
  intro t
  rw [blockLaw,Law.push_sum]
  change (∑ x ∈ xs N n, xwt N x •
    ((∏ i : Fin n, W.W (x i) (sign (n+1) i * t)) *
    W.W ((∑ i : Fin n, sign (n+1) i * x i) - b) (-t))) =
    ∑ s ∈ (xs N n).sigma (ys W b), (xwt N s.1 * ywt W b s.1 s.2) • phase (t • freq s)
  rw [sum_sigma]
  apply sum_congr rfl
  intro x _
  simp only [mul_smul,← smul_sum]
  rw [← block_expand,Fin.prod_univ_castSucc (fun i => W.W (extendX b x i) (sign (n+1) i * t))]
  have neg : sign (n+1) n = -1 := by unfold sign; split <;> omega
  simp only [extendX,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,
    neg,neg_one_mul]
#print axioms block_spectrum
end Folk
