module

public import Erdos531FolkmanBounds.Tower4.Replace

/-! REPORT7 §7 line 346. Scaling the interval and its progressions. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k m n d s : ℕ} {χ : ℕ → Bool}

theorem FS.scale (hd : 0 < d) (fit : d*s ≤ n)
    (h : FS k s (fun i => χ (d*i))) : FS k n χ := by
  obtain ⟨a,inj,pos,t,c,u⟩ := h
  refine ⟨fun i => d*a i,fun _ _ e => inj (Nat.eq_of_mul_eq_mul_left hd e),
    fun _ => Nat.mul_pos hd (pos _),?_,c,fun T b => ?_⟩
  · rw [← mul_sum]
    exact (Nat.mul_le_mul_left _ t).trans fit
  rw [← mul_sum]
  exact u T b

def Prog.scale (P : Prog) (d : ℕ) (hd : 0 < d) : Prog :=
  ⟨d*P.start,d*P.step,P.len,Nat.mul_pos hd P.hs,Nat.mul_pos hd P.hd,P.hl⟩

theorem Prog.scale_at (P : Prog) (hd : 0 < d) (i : ℕ) :
    (P.scale d hd).atIndex i = d*P.atIndex i := by simp [scale,atIndex,mul_add,mul_assoc]
theorem Prog.scale_vol (P : Prog) (hd : 0 < d) :
    (P.scale d hd).vol = d*P.vol := Nat.mul_assoc _ _ _

def grow (R : Fin m → Prog) (hd : 0 < d) := fun i => (R i).scale d hd

theorem rate_grow (R : Fin m → Prog) (hd : 0 < d) (fit : d*s ≤ n)
    (χ : ℕ → Bool) (c : Bool) :
    rate R (colourInd s (fun i => χ (d*i)) c) ≤ rate (grow R hd) (colourInd n χ c) := by
  rw [rate_eq,rate_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨mx,u⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mx,?_⟩
  intro T mt
  obtain ⟨a,b⟩ := u T mt
  simp only [grow,Prog.scale_at,← mul_sum]
  exact ⟨(Nat.mul_le_mul_left _ a).trans fit,b⟩

def Nested (k : ℕ) (R : Fin m → Prog) :=
  ∀ i j : Fin m, i.val+1 = j.val → (R j).step ∣ (R i).step ∧
    invU k k ^ 100 * (R i).vol ≤ (R j).vol

variable {R : Fin m → Prog}

theorem Nested.growing (h : Nested k R) (hd : 0 < d) : Nested k (grow R hd) := by
  intro i j adj
  obtain ⟨a,b⟩ := h i j adj
  refine ⟨Nat.mul_dvd_mul_left d a,?_⟩
  rw [grow,grow,Prog.scale_vol,Prog.scale_vol,mul_left_comm]
  exact Nat.mul_le_mul_left _ b

theorem Nested.ordered (h : Nested k R) (hk : 2 ≤ k)
    (i j : Fin m) (le : i ≤ j) :
    (R j).step ∣ (R i).step ∧ (R i).vol ≤ (R j).vol := by
  have a (l : ℕ) (hl : l < m) (b : i.val ≤ l) :
      (R ⟨l,hl⟩).step ∣ (R i).step ∧ (R i).vol ≤ (R ⟨l,hl⟩).vol := by
    induction l, b using Nat.le_induction with
    | base => exact ⟨dvd_refl _,le_rfl⟩
    | succ l le ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      obtain ⟨c,d⟩ := h ⟨l,by omega⟩ ⟨l+1,hl⟩ rfl
      exact ⟨c.trans u,v.trans ((Nat.le_mul_of_pos_left _
        (pow_pos (invU_pos hk k) 100)).trans d)⟩
  exact a j.val j.isLt le

theorem Nested.append {P : Prog} (h : Nested k R)
    (div : ∀ i, P.step ∣ (R i).step)
    (vol : ∀ i, invU k k ^ 100 * (R i).vol ≤ P.vol) :
    Nested k (stack R P) := by
  intro i j e
  cases i using Fin.lastCases with
  | last => simp only [Fin.val_last] at e; omega
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa only [stack_cast,stack_last] using And.intro (div i) (vol i)
    | cast j => simpa only [stack_cast] using h i j e

theorem eps_iff (hk : 2 ≤ k) {a b : ℕ} :
    (a:ℝ) ≤ epsilon k*b ↔ invU k k^100*a ≤ b := by
  have t := invU_pos hk k
  rw [epsilon,u,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  norm_cast

#print axioms Nested.append
#print axioms rate_grow
end Folk
