module

public import Erdos531FolkmanBounds.Tower4.SignedBias

/-! REPORT7 §7 lines 350 and 361. Every long AP inside the target
interval supplies a legal refinement of the top progression. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k n h D b H : ℕ} {P : Prog} {χ : ℕ → Bool} {c : Bool}

def NoRise (k n h : ℕ) (χ : ℕ → Bool) (c : Bool) (P : Prog) :=
  ∀ Q : Prog, P.step ∣ Q.step → (Q.vol:ℝ) ≤ epsilon k*P.vol → h ≤ Q.len^bigB k →
    Q.avgOn (colourInd n χ c) ≤ P.avgOn (colourInd n χ c) + increment k

def balanced (g : ℕ → ℝ) (α : ℝ) (D b H j : ℕ) : ℝ :=
  if j ∈ Icc 1 H then g (b+D*j)-α else 0

theorem balanced_support (g : ℕ → ℝ) (α : ℝ) (D b H : ℕ) :
    ∀ i, i ∉ Icc 1 H → balanced g α D b H i = 0 := fun _ m => ite_eq_right m

theorem Prog.bounds (P : Prog) (n : ℕ) (χ : ℕ → Bool) (c : Bool) :
    0 ≤ P.avgOn (colourInd n χ c) ∧ P.avgOn (colourInd n χ c) ≤ 1 :=
  ⟨le_avg P.nonempty (fun _ _ => (colour_bounds _ _ _ _).1),
    avg_le P.nonempty (fun _ _ => (colour_bounds _ _ _ _).2)⟩

theorem balanced_bound (P : Prog) (n : ℕ) (χ : ℕ → Bool) (c : Bool) (D b H j : ℕ) :
    |balanced (colourInd n χ c) (P.avgOn (colourInd n χ c)) D b H j| ≤ 1 := by
  unfold balanced
  split
  · rw [abs_le]
    have a := P.bounds n χ c
    have t := colour_bounds n χ c (b+D*j)
    constructor <;> linarith
  simp

theorem Prog.vol_bound (P : Prog) (inside : P.inside n) (long : 2 ≤ P.len) :
    P.vol ≤ 2*n := by
  have a := inside (P.len-1) (by omega)
  unfold vol
  unfold atIndex at a
  have e := Nat.mul_le_mul_left P.step (by omega : P.len ≤ 2*(P.len-1))
  linarith

theorem NoRise.low (no : NoRise k n h χ c P) (_hk : 2 ≤ k) (hh : 2^bigB k ≤ h)
    (le : h ≤ H) (hd : 0 < D) (div : P.step ∣ D) (fit : 2*(D:ℝ)*H ≤ epsilon k*P.vol)
    (b : ℕ) :
    LowParts k H (balanced (colourInd n χ c) (P.avgOn (colourInd n χ c)) D b H) := by
  intro A sub ap len
  obtain ⟨x,d,l,p,lpos,rfl⟩ := ap
  have inj : Function.Injective (fun i => x+d*i) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel e)
  rw [card_image_of_injective _ inj,card_range] at len ⊢
  have lg : 2 ≤ l := le_of_pow_le_pow_left₀ (bigB_pos k).ne' (Nat.zero_le _)
    (hh.trans (le.trans len))
  have m (i) (hi : i ∈ range l) := sub (mem_image_of_mem (fun i => x+d*i) hi)
  have xp : 1 ≤ x := by simpa using (mem_Icc.mp (m 0 (mem_range.mpr lpos))).1
  let R : Prog := ⟨x,d,l,xp,p,lpos⟩
  let Q : Prog := ⟨b+D*x,D*d,l,Nat.add_pos_right _ (Nat.mul_pos hd xp),Nat.mul_pos hd p,lpos⟩
  have v : (Q.vol:ℝ) ≤ epsilon k*P.vol := by
    have u : R.vol ≤ 2*H := R.vol_bound (fun i hi => (mem_Icc.mp (m i (mem_range.mpr hi))).2) lg
    apply le_trans _ fit
    have e : Q.vol = D*R.vol := Nat.mul_assoc _ _ _
    rw [e,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast u : (R.vol:ℝ) ≤ 2*H)
      (Nat.cast_nonneg (α := ℝ) D)]
  have t := no Q (dvd_mul_of_dvd_left div d) v (le.trans len)
  rw [Prog.avgOn,avg,card_range,div_le_iff₀ (by exact_mod_cast Q.hl : (0:ℝ) < Q.len)] at t
  rw [sum_image inj.injOn]
  have e (i) (hi : i ∈ range l) :
      balanced (colourInd n χ c) (P.avgOn (colourInd n χ c)) D b H (x+d*i) =
      colourInd n χ c (Q.atIndex i) - P.avgOn (colourInd n χ c) := by
    rw [balanced,ite_eq_left (m i hi)]
    simp [Prog.atIndex,Q,mul_add,mul_assoc,add_assoc]
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  change (∑ i ∈ range l, colourInd n χ c (Q.atIndex i)) ≤
    (P.avgOn (colourInd n χ c)+increment k)*l at t
  linarith

#print axioms NoRise.low
end Folk
