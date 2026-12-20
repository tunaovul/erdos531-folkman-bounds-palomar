module

public import Erdos531FolkmanBounds.Tower4.BaseFlat

/-! REPORT7 §2 line 33, §5.2 line 247. Closure of one-slot
admissibility under operations that do not translate that slot. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Folk

variable {α β : Type}
def Law.bindPairs (μ : Law α) (ν : α → Law β) : Law ((_i : α) × β) where
  supp := μ.supp.sigma (fun i => (ν i).supp)
  wt p := μ.wt p.1 * (ν p.1).wt p.2
  nn p m := mul_nonneg (μ.nn _ (mem_sigma.mp m).1) ((ν _).nn _ (mem_sigma.mp m).2)
  total := by
    rw [sum_sigma]
    apply le_trans _ μ.total
    apply sum_le_sum
    intro i hi
    dsimp only
    rw [← mul_sum]
    exact mul_le_of_le_one_right (μ.nn _ hi) (ν i).total

def triangleLaw {N : ℕ} (hn : 0 < N) : Law ℤ :=
  ⟨box N,D N,fun _ _ => D_nn _ _,(D_total hn).le⟩
def vecLaw {N : ℕ} (hn : 0 < N) (n : ℕ) : Law (Fin n → ℤ) :=
  ⟨xs N n,xwt N,fun _ _ => prod_nonneg fun _ _ => D_nn _ _,(sum_xwt hn n).le⟩

theorem admissible.one : admissible (fun _ => 1) := by
  let μ : Law Tor := ⟨{0},fun _ => 1,fun _ _ => zero_le_one,by simp⟩
  exact ⟨⟨1,Nat.one_pos,fun _ => rfl⟩,μ,fun x => by simp [μ]⟩

theorem admissible.bound {f : ℤ → ℂ} (h : admissible f) (x : ℤ) : ‖f x‖ ≤ 1 := by
  obtain ⟨μ,hμ⟩ := h.2
  exact hμ.bound x

theorem admissible.dilate {f : ℤ → ℂ} (h : admissible f) (a : ℤ) :
    admissible (fun x => f (a*x)) := by
  obtain ⟨⟨p,hp,per⟩,μ,hs⟩ := h
  refine ⟨⟨p,hp,?_⟩,μ.push (fun b => a • b),?_⟩
  · intro x
    have k := per.zsmul a (a*x)
    simpa [mul_add,zsmul_eq_mul] using k
  intro x
  dsimp only
  rw [hs,Law.push_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_comm,mul_smul]

theorem admissible.mul {f g : ℤ → ℂ} (h : admissible f) (k : admissible g) :
    admissible (fun x => f x * g x) := by
  obtain ⟨⟨p,hp,per⟩,μ,hμ⟩ := h
  obtain ⟨⟨q,hq,per'⟩,ν,hν⟩ := k
  let M := μ.bindPairs (fun _ => ν)
  refine ⟨⟨p*q,Nat.mul_pos hp hq,?_⟩,M.push (fun z => z.1 + z.2),?_⟩
  · intro x
    have a := per.nat_mul q x
    have b := per'.nat_mul p x
    dsimp only
    rw [Nat.cast_mul,b,mul_comm (p:ℤ),a]
  intro x
  dsimp only
  rw [hμ,hν,Law.push_sum,sum_mul]
  unfold M Law.bindPairs
  dsimp only
  rw [sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [smul_add,phase_add,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem admissible.reflect {f : ℤ → ℂ} (h : admissible f) (x : ℤ) :
    f (-x) = conj (f x) := by
  obtain ⟨μ,hμ⟩ := h.2
  rw [hμ,hμ,map_sum]
  apply sum_congr rfl
  intro a _
  rw [neg_smul,phase_neg,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]

theorem admissible.square {f : ℤ → ℂ} (h : admissible f) :
    admissible (fun x => (↑(‖f x‖^2 : ℝ) : ℂ)) := by
  have t := h.mul (h.dilate (-1))
  simpa only [neg_one_mul,h.reflect,Complex.mul_conj,Complex.normSq_eq_norm_sq] using t

theorem admissible.product (s : Finset α) (f : α → ℤ → ℂ)
    (hf : ∀ i, admissible (f i)) : admissible (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using admissible.one
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hf i).mul ih

theorem admissible.mix (μ : Law α) (f : α → ℤ → ℂ) (hf : ∀ i, admissible (f i)) :
    admissible (fun x => ∑ i ∈ μ.supp, μ.wt i • f i x) := by
  choose p hp per using fun i => (hf i).1
  choose ν spec using fun i => (hf i).2
  let P := ∏ i ∈ μ.supp, p i
  refine ⟨⟨P,prod_pos (fun i _ => hp i),?_⟩,(μ.bindPairs ν).push Sigma.snd,?_⟩
  · intro x
    apply sum_congr rfl
    intro i hi
    obtain ⟨n,hn⟩ := dvd_prod_of_mem p hi
    have e : (P:ℤ) = n*(p i:ℤ) := by unfold P; rw [hn,Nat.cast_mul,mul_comm]
    rw [e,per i |>.nat_mul n x]
  intro x
  dsimp only
  rw [Law.push_sum]
  unfold Law.bindPairs
  dsimp only
  rw [sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [spec i x,smul_sum]
  exact sum_congr rfl fun j _ => (mul_smul _ _ _).symm

theorem admissible.av {N : ℕ} (hn : 0 < N) (f : ℤ → ℤ → ℂ) (h : ∀ j, admissible (f j)) :
    admissible (fun x => Folk.av N (fun j => f j x)) :=
  admissible.mix (triangleLaw hn) f h

theorem admissible.vec {N : ℕ} (hn : 0 < N) {n : ℕ} (f : (Fin n → ℤ) → ℤ → ℂ)
    (h : ∀ j, admissible (f j)) : admissible (fun x => vecAv N (fun j => f j x)) :=
  admissible.mix (vecLaw hn n) f h

#print axioms admissible.mix
#print axioms admissible.square
end Folk
