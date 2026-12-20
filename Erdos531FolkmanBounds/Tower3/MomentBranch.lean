module

public import Erdos531FolkmanBounds.Tower3.MomentSetup

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

def Result (k m n : ℕ) (χ : ℕ → Bool) :=
  ∃ (R : Fin m → Prog) (c : Bool),
    (∀ i, (R i).inside n) ∧ Nested k R ∧ (∀ i, n ≤ (R i).len ^ countCost k m) ∧
    chance k m ≤ Folk.rate R (colourInd n χ c)

def Count (k m : ℕ) := ∀ (n : ℕ) (χ : ℕ → Bool),
    ¬ FS k n χ → 2^(countCost k m ^ 2) ≤ n → Result k m n χ

theorem initial {k : ℕ} (hk : 2 ≤ k) : Count k 1 := by
  intro n χ _ large
  have np : 0 < n := lt_of_lt_of_le (by positivity) large
  let P : Fin 1 → Prog := fun _ => ⟨1,1,n,by decide,by decide,np⟩
  have inside (i) : (P i).inside n := by
    intro x hx
    change x < n at hx
    change 1 + 1*x ≤ n
    omega
  have sub : domain P ⊆ successes P n χ true ∪ successes P n χ false := by
    intro x hx
    let y := (P 0).atIndex (x 0)
    have h : x ∈ successes P n χ (χ y) := by
      refine mem_filter.mpr ⟨hx,?_⟩
      intro T nt
      obtain ⟨i,hi⟩ := nt
      have e : T = {0} := by
        ext j
        have : i = j := Subsingleton.elim _ _
        have a : j = 0 := Subsingleton.elim _ _
        exact iff_of_true (this ▸ hi) (mem_singleton.mpr a)
      rw [e,sum_singleton]
      exact ⟨inside 0 _ (mem_range.mp (Fintype.mem_piFinset.mp hx 0)),rfl⟩
    cases r : χ y <;> rw [r] at h
    · exact mem_union_right _ h
    · exact mem_union_left _ h
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [domain_card] at a
  have b : ∃ c, (∏ i, (P i).len) ≤ invP k 1 * (successes P n χ c).card := by
    rw [invP]
    by_cases e : (∏ i, (P i).len) ≤ 2 * (successes P n χ true).card
    · exact ⟨true,e⟩
    exact ⟨false,by omega⟩
  obtain ⟨c,hc⟩ := b
  refine ⟨P,c,inside,?_,?_,(chance_half hk).trans (by simpa [prob,invP,one_div] using (rate_iff hk P n χ c).mpr hc)⟩
  · intro i j adj
    omega
  · intro i
    exact Nat.le_self_pow ((fee_pos hk).trans_le (count_min hk 1)).ne' _



variable {k m a H d n L : ℕ} {χ : ℕ → Bool} {A : Bool → Prog}

theorem branch {P : Prog} {R : Fin m → Prog} (hk : 2 ≤ k) (mk : m ≤ k)
    (s : Setup k a H R P) {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (peak : γ k ≤ P.avgOn g) (old : chance k m ≤ Folk.rate (grow R P.hd) g) :
    chance k (m+1) ≤ Folk.rate (stack (grow R P.hd) P) g ∨ Improved k m P g := by
  by_cases b : Improved k m P g
  · exact Or.inr b
  have h := profile_colour P g hg
  have p := (floor_pos k).trans_le
    ((floor_mean hk).trans (peak.trans_eq (profile_mean P g).symm))
  have low (j : ℕ) (_ : 0 < j) (l : j ≤ m) :
      raw (profile P g) j a H (order k) < gain k j (cycMean (profile P g)) :=
    lt_of_not_ge fun t => b (improve hk s hg peak (l.trans mk) t)
  have hh : 0 < H := lt_of_lt_of_le (by positivity) s.large
  exact Or.inl (extend hk mk R hg peak s.small (infrequent hk mk h p s.div s.fit hh low) old)

theorem stage_raise (hk : 2 ≤ k) (hm : 1 ≤ m) (mk : m+1 ≤ k)
    (prev : Count k m) (miss : ¬ FS k n χ) (fail : ¬ Result k (m+1) n χ)
    (a : Peaks n χ d L A) (size : Stage k m L)
    (finish : ∀ T : ℕ, 0 < T → L ≤ T ^ stageCost k m → n ≤ T ^ countCost k (m+1)) :
    ∃ c, Improved k m (A c) (colourInd n χ c) := by
  have hd : 0 < d := (a.step true) ▸ (A true).hd
  have fit : d * short k L ≤ n :=
    (Nat.mul_le_mul_left d (short_le k L)).trans a.fit
  have miss' : ¬ FS k (short k L) (fun i => χ (d*i)) := fun h => miss (FS.scale hd fit h)
  obtain ⟨R,c,inside,chain,big,good⟩ := prev _ _ miss' size.input
  have ed := a.step c
  have el := a.len c
  subst d
  subst L
  let P := A c
  let S := grow R P.hd
  let j : Fin m := ⟨0,hm⟩
  have low (i) := size.lower _ (big i)
  have u := setup hk P inside low chain j (fun i => Nat.zero_le i.val)
  have peak := peak_lower hk miss (a.peak c) size.big a.fit
  have old := good.trans (rate_grow R P.hd fit χ c)
  rcases branch hk (by omega) u (colour_bounds _ _ _) peak old with succ|b
  · exfalso
    apply fail
    refine ⟨stack S P,c,?_,u.chain,?_,succ⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rw [stack_last]; exact (a.peak c).inside
      | cast i =>
        rw [stack_cast]
        intro x hx
        change ((R i).scale P.step P.hd).atIndex x ≤ n
        rw [Prog.scale_at]
        exact (Nat.mul_le_mul_left _ (inside i x hx)).trans fit
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [stack_last]
      exact finish P.len P.hl (Nat.le_self_pow (stage_pos hk m).ne' _)
    | cast i =>
      rw [stack_cast]
      exact finish (R i).len (R i).hl (low i).keep
  exact ⟨c,b⟩

#print axioms initial
#print axioms branch
#print axioms stage_raise
end Folk.Moment
