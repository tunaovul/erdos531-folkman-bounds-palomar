module

public import Erdos531FolkmanBounds.Tower4.Diameter

/-! REPORT7 §2 lines 55–65 and §5.2 line 251. Product of column
laws before imposing the horizontal relation. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def Plane.zoom (W : Plane) (Q P : ℕ) : Plane where
  W x t := W.W (Q*x) (P*t)
  μ x := (W.μ (Q*x)).push (fun a => P • a)
  rows _ := (W.rows _).dilate P
  rowPeriod x := ((W.rowAdm (Q*x)).dilate P).1
  cols t := (W.cols (P*t)).dilate Q
  bounded _ _ := W.bounded _ _

def allCols (W : Plane) (n : ℕ) (t : ℤ) : Law (Fin (n+1) → Tor) where
  supp := Fintype.piFinset fun i : Fin (n+1) => (W.ν (sign (n+1) i * t)).supp
  wt z := ∏ i : Fin (n+1), (W.ν (sign (n+1) i * t)).wt (z i)
  nn z h := prod_nonneg fun i _ => (W.ν _).nn _ (Fintype.mem_piFinset.mp h i)
  total := by
    rw [← prod_univ_sum (fun i : Fin (n+1) => (W.ν (sign (n+1) i * t)).supp)
      (fun i => (W.ν (sign (n+1) i * t)).wt)]
    exact prod_le_one₀ (fun i _ => sum_nonneg (W.ν _).nn) (fun i _ => (W.ν _).total)

def tilt {n : ℕ} (z : Fin (n+1) → Tor) (i : Fin n) :=
  z i.castSucc + sign (n+1) i • z (Fin.last n)

theorem tilt_phase {n : ℕ} (x : Fin n → ℤ) (z : Fin (n+1) → Tor) (Q : ℕ) :
    (∏ i, phase (((Q:ℤ)*extendX 0 x i) • z i)) =
    ∏ i, phase (x i • Q • tilt z i) := by
  rw [← phase_sum,← phase_sum,Fin.sum_univ_castSucc]
  simp only [extendX,Fin.snoc_castSucc,Fin.snoc_last,sub_zero,mul_sum,sum_smul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [tilt,smul_add,mul_smul,natCast_zsmul]
  rw [smul_comm Q (x i),smul_comm (sign (n+1) i) (x i),smul_comm Q (x i)]

theorem tilt_expand (W : Plane) {n : ℕ} (x : Fin n → ℤ) (Q : ℕ) (t : ℤ) :
    (∏ i, W.W (Q * extendX 0 x i) (sign (n+1) i * t)) =
    ∑ z ∈ (allCols W n t).supp, (allCols W n t).wt z •
      ∏ i, phase (x i • Q • tilt z i) := by
  simp only [W.column]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro z _
  simp only [Complex.real_smul,prod_mul_distrib,allCols,Complex.ofReal_prod,tilt_phase]

theorem tilt_av {n : ℕ} (N Q : ℕ) (z : Fin (n+1) → Tor) :
    vecAv N (fun x : Fin n → ℤ => ∏ i, phase (x i • Q • tilt z i)) =
    ↑(∏ i, K N (Q • tilt z i)) := by
  rw [Complex.ofReal_prod]
  simp only [← transform,av,vecAv,Complex.real_smul,Complex.ofReal_prod]
  rw [prod_univ_sum]
  exact sum_congr rfl fun x _ => (prod_mul_distrib).symm

theorem homogeneous (W : Plane) {n : ℕ} (hn : 0 < n) (N Q P : ℕ) (t : ℤ) :
    (W.zoom Q P).C N (n+1) 0 t =
    ↑((allCols W n (P*t)).ev (fun z => ∏ i, K N (Q • tilt z i))) := by
  have eq (x : Fin n → ℤ) :
      (∏ i, W.W (Q * extendX 0 x i) (sign (n+1) i * (P*t))) =
        (∏ i, (W.zoom Q P).W (x i) (sign (n+1) i * t)) *
        (W.zoom Q P).W ((∑ i : Fin n, sign (n+1) i*x i) - 0) (-t) := by
    rw [Fin.prod_univ_castSucc]
    have neg : sign (n+1) n = -1 := by unfold sign; split <;> omega
    simp only [extendX,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last,Fin.val_castSucc,
      Plane.zoom,neg,neg_one_mul,mul_neg]
    congr 1
    exact prod_congr rfl fun i _ => by rw [mul_left_comm (sign (n+1) i)]
  rw [show (W.zoom Q P).C N (n+1) 0 t = vecAv N (fun x : Fin n → ℤ =>
    ∏ i, W.W (Q * extendX 0 x i) (sign (n+1) i * (P*t))) by
      simp only [eq]; rfl]
  simp only [tilt_expand,Law.ev,Complex.ofReal_sum,
    Complex.ofReal_mul,← Complex.real_smul,← tilt_av,vecAv,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem prod_loss {α : Type} (u : Finset α) {f g : α → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ i, 0 ≤ f i) (uf : ∀ i, f i ≤ 1) (hg : ∀ i, 0 ≤ g i)
    (ug : ∀ i, g i ≤ 1) (loss : ∀ i, f i ≤ g i + s) :
    (∏ i ∈ u, f i) ≤ (∏ i ∈ u, g i) + u.card*s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ]
    have a := mul_le_mul_of_nonneg_right (loss i) (prod_nonneg (s := u) (fun j _ => hf j))
    have b := mul_le_mul_of_nonneg_left ih (hg i)
    have c := prod_le_one₀ (s := u) (fun j _ => hf j) (fun j _ => uf j)
    linarith [mul_le_of_le_one_right hs c,
      mul_le_of_le_one_left (by positivity : 0 ≤ (u.card:ℝ)*s) (ug i)]


theorem homogeneous_one (W : Plane) {n : ℕ} (hn : 0 < n) (N : ℕ) (t : ℤ) :
    W.C N (n+1) 0 t =
    ↑((allCols W n t).ev (fun z => ∏ i, K N (tilt z i))) := by
  simpa only [Plane.C, Plane.zoom, Nat.cast_one, one_mul, one_smul] using
    homogeneous W hn N 1 1 t

theorem C_real (W : Plane) {n : ℕ} (hn : 0 < n) (N : ℕ) (t : ℤ) :
    UnitReal (W.C N (n+1) 0 t) := by
  rw [homogeneous_one W hn]
  simp only [UnitReal,Complex.ofReal_re]
  exact ⟨Law.ev_nn _ fun _ _ => prod_nonneg fun _ _ => K_nn _ _,
    Law.sum_le _ zero_le_one fun _ _ => prod_le_one₀ (fun _ _ => K_nn _ _) (fun _ _ => K_le _ _),
    trivial⟩

theorem C_change (W : Plane) {n : ℕ} (hn : 0 < n) {N M Q : ℕ} (P : ℕ) {s : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hs : 0 ≤ s) (fit : (Q:ℝ)*M ≤ s*N) (t : ℤ) :
    (W.C N (n+1) 0 (P*t)).re ≤ ((W.zoom Q P).C M (n+1) 0 t).re + n*(2*s) := by
  rw [homogeneous_one W hn,homogeneous W hn,Complex.ofReal_re,Complex.ofReal_re]
  apply Law.ev_loss _ (by positivity)
  intro z
  simpa only [card_univ,Fintype.card_fin] using
    prod_loss (univ : Finset (Fin n)) (f := fun i => K N (tilt z i))
      (g := fun i => K M (Q • tilt z i)) (by positivity : 0 ≤ 2*s)
      (fun _ => K_nn _ _) (fun _ => K_le _ _) (fun _ => K_nn _ _) (fun _ => K_le _ _)
      (fun i => K_diameter hN hM fit _)
#print axioms C_change
#print axioms C_real
end Folk
