module

public import Erdos531FolkmanBounds.Tower4.CountBase
public import Erdos531FolkmanBounds.Tower4.StageSize

/-! REPORT7 §7 lines 340–365. Either the induction closes at this
stage, or a colour has a density increment of the required size. -/

@[expose] public section

noncomputable section
namespace Folk

variable {k m n L d : ℕ} {χ : ℕ → Bool} {A : Bool → Prog}

structure Peaks (n : ℕ) (χ : ℕ → Bool) (d L : ℕ) (A : Bool → Prog) : Prop where
  fit : d*L ≤ n
  step : ∀ c, (A c).step = d
  len : ∀ c, (A c).len = L
  peak : ∀ c, Peak n χ c (A c)

theorem peaks_exist (χ : ℕ → Bool) (hd : 0 < d) (hl : 0 < L) (fit : d*L ≤ n) :
    ∃ A, Peaks n χ d L A := by
  choose A e f h using fun c => peak_exists χ c hd hl fit
  exact ⟨A,fit,e,f,h⟩

theorem Peaks.vol (a : Peaks n χ d L A) (c : Bool) : (A c).vol = d*L := by
  rw [Prog.vol,a.step,a.len]

def Raise (k m n d L : ℕ) (χ : ℕ → Bool) (A : Bool → Prog) :=
  ∃ (c : Bool) (Q : Prog), d ∣ Q.step ∧ (Q.vol:ℝ) ≤ epsilon k*(d*L:ℕ) ∧
    L ≤ Q.len ^ baseR k m ∧
    (A c).avgOn (colourInd n χ c) + increment k < Q.avgOn (colourInd n χ c)

theorem raise_of_failure (hk : 2 ≤ k) (hm : 1 ≤ m) (mk : m+1 ≤ k)
    (prev : CountAt k m) (miss : ¬ FS k n χ) (fail : ¬ CResult k (m+1) n χ)
    (a : Peaks n χ d L A) (size : StageSize k m L)
    (finish : ∀ T : ℕ, 0 < T → L ≤ T ^ baseR k m → n ≤ T ^ E k (m+1)) :
    Raise k m n d L χ A := by
  have hd : 0 < d := (a.step true) ▸ (A true).hd
  have fit : d * lowerLen k L ≤ n :=
    (Nat.mul_le_mul_left d (by have := lower_twice hk L; omega : lowerLen k L ≤ L)).trans a.fit
  have miss' : ¬ FS k (lowerLen k L) (fun i => χ (d*i)) := fun h => miss (FS.scale hd fit h)
  obtain ⟨R,c,inside,chain,big,good⟩ :=
    prev _ _ miss' size.input
  have ed := a.step c
  have el := a.len c
  subst d
  subst L
  let P := A c
  let S := grow R P.hd
  let j : Fin m := ⟨0,hm⟩
  have low (i) := size.lower _ (big i)
  obtain ⟨adj,layout⟩ := new_layout hk mk P inside (fun i => (low i).long)
    chain j (fun i => Nat.zero_le i.val) (low j).inverse
  by_contra h
  have no : NoRise k n (perturbLen k (R j).len) χ c P := by
    intro Q div cost len
    exact le_of_not_gt fun gain => h ⟨c,Q,div,cost,(low j).restart Q.len Q.hl len,gain⟩
  have peak := peak_lower hk miss (a.peak c) size.big a.fit
  have old := good.trans (rate_grow R P.hd fit χ c)
  apply fail
  refine ⟨stack S P,c,?_,adj,?_,layout.success hm no peak old⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [stack_last]; exact (a.peak c).inside
    | cast i =>
      rw [stack_cast]
      intro x hx
      change ((R i).scale P.step P.hd).atIndex x ≤ n
      rw [Prog.scale_at]
      exact (Nat.mul_le_mul_left _ (inside i x hx)).trans fit
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [stack_last]
      exact finish P.len P.hl (Nat.le_self_pow (baseR_pos hk hm).ne' _)
    | cast i =>
      rw [stack_cast]
      exact finish (R i).len (R i).hl (low i).keep

#print axioms raise_of_failure
end Folk
