module

public import Erdos531FolkmanBounds.Tower3.MomentCount

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


variable {k m n : ℕ}

theorem collision (hk : 2 ≤ k) : k^2*denom k k < countCost k k := by
  have a : k^2 ≤ 2^(31*k) :=
    (by omega : k^2 ≤ 100*k^2).trans ((hundred_sq hk).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have v : denom k k ≤ rare k := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
    (denom_small hk le_rfl)
  have t : k^2*rare k < Z₀ k := cost_combine hk a (Nat.pow_le_pow_right (by decide) (by omega))
  exact ((Nat.mul_le_mul_left _ v).trans_lt t).trans_le ((Nat.le_mul_of_pos_left _
    (by decide : 0 < 16)).trans ((fee_margin hk).trans (count_min hk k)))

theorem success_card (P : Fin m → Prog) (χ : ℕ → Bool) (c : Bool)
    (h : chance k m ≤ Folk.rate P (colourInd n χ c)) :
    (domain P).card ≤ denom k m * (successes P n χ c).card := by
  have p := denom_pos k m
  have q := card_pos.mpr (domain_nonempty P)
  rw [rate_eq,chance,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm (↑(successes P n χ c).card : ℝ)] at h
  exact_mod_cast h

theorem finite_sums (hk : 2 ≤ k) (size : 2^(countCost k k ^ 2) ≤ n) (χ : ℕ → Bool) :
    FS k n χ := by
  by_contra fail
  obtain ⟨P,c,_,_,long,h⟩ := count hk (by omega : 1 ≤ k) le_rfl n χ fail size
  have success := success_card P χ c h
  have all (x) (hx : x ∈ successes P n χ c) : ¬ Function.Injective (values P x) := by
    intro inj
    have e := (mem_filter.mp hx).2
    have u : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    exact fail ⟨values P x,inj,fun i => (P i).positive _,(e _ u).1,c,fun T t => (e T t).2⟩
  have len (i : Fin k) : countCost k k ≤ (P i).len := by
    have t := size.trans (long i)
    rw [sq,pow_mul] at t
    have p := (fee_pos hk).trans_le (count_min hk k)
    exact Nat.lt_two_pow_self.le.trans (le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _) t)
  have b := no_injection P (s := successes P n χ c) (filter_subset _ _) all len
  have t := Nat.mul_le_mul_left (k^2) success
  have z : 0 < (successes P n χ c).card := Nat.pos_of_mul_pos_left
    ((card_pos.mpr (domain_nonempty P)).trans_le success)
  exact (Nat.mul_lt_mul_of_pos_left (collision hk) z).not_ge
    ((b.trans t).trans_eq (by ring))

#print axioms collision
#print axioms success_card
#print axioms finite_sums
end Folk.Moment
