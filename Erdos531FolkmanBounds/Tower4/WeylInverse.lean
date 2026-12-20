module

public import Erdos531FolkmanBounds.Tower4.Differences

/-! REPORT7 §5.1 lines 235–241. At each differencing step, pigeonhole the
small denominator obtained by induction, then take a short difference. -/

@[expose] public section

open Finset
namespace Folk

def Minor (X D : ℕ) (a : Tor) := ∃ l : ℕ, 1 ≤ l ∧ l ≤ D ∧ X*‖l • a‖ ≤ D

theorem popular {D X : ℕ} {S : Finset ℤ} (large : X < D*S.card)
    {a : Tor} (good : ∀ h ∈ S, Minor X D (h • a)) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ D ∧ ∃ T ⊆ S, X < D^2*T.card ∧
      ∀ h ∈ T, (X:ℝ)*‖l • (h • a)‖ ≤ D := by
  classical
  have ex (h : ℤ) : ∃ l : ℕ, h ∈ S → 1 ≤ l ∧ l ≤ D ∧ (X:ℝ)*‖l • (h • a)‖ ≤ D := by
    by_cases m : h ∈ S
    · obtain ⟨l,p⟩ := good h m
      exact ⟨l,fun _ => p⟩
    exact ⟨0,fun k => (m k).elim⟩
  choose f hf using ex
  let I := Icc 1 D
  have maps (h) (m : h ∈ S) : f h ∈ I := mem_Icc.mpr ⟨(hf h m).1,(hf h m).2.1⟩
  let T l := S.filter fun h => f h = l
  have size : S.card = ∑ l ∈ I, (T l).card := card_eq_sum_card_fiberwise maps
  have ne : 0 < D := Nat.pos_of_ne_zero fun e => by simp [e] at large
  have found : ∃ l ∈ I, X < D^2*(T l).card := by
    by_contra! bad
    have g := sum_le_sum bad
    rw [← mul_sum,← size,sum_const,smul_eq_mul,show I.card = D by simp [I]] at g
    exact (Nat.mul_lt_mul_of_pos_left large ne).not_ge (by rw [sq,mul_assoc] at g; exact g)
  obtain ⟨l,m,b⟩ := found
  refine ⟨l,(mem_Icc.mp m).1,(mem_Icc.mp m).2,T l,filter_subset _ _,b,?_⟩
  intro h mh
  obtain ⟨k,e⟩ := mem_filter.mp mh
  rw [← e]
  exact (hf h k).2.2

theorem descend {D X : ℕ} (hd : 8 ≤ D) {S : Finset ℤ} (sub : S ⊆ box X)
    (large : X < D*S.card) {a : Tor} (good : ∀ h ∈ S, Minor X D (h • a)) :
    Minor X (D^4) a := by
  have u : 1 ≤ D := by omega
  have b : 1 ≤ D^4 := Nat.one_le_pow 4 D u
  by_cases small : X ≤ D^4
  · refine ⟨1,le_rfl,b,?_⟩
    rw [one_smul]
    have h := AddCircle.norm_le_half_period 1 (x := a) one_ne_zero
    rw [abs_one] at h
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith : ‖a‖ ≤ 1)).trans
      (by exact_mod_cast small)
  obtain ⟨l,lp,lb,T,m,count,t⟩ := popular large good
  have many : 4*X+1 < T.card * D^3 := by
    have g := Nat.mul_lt_mul_of_pos_left count (by omega : 0 < D)
    rw [show D*(D^2*T.card) = T.card*D^3 by ring] at g
    have j := Nat.mul_le_mul_right X hd
    omega
  have fit : D^3 ≤ X := (Nat.pow_le_pow_right u (by decide : 3 ≤ 4)).trans
    (le_of_not_ge small)
  obtain ⟨x,hx,y,hy,lt,le⟩ := close_hits (m.trans sub) fit many
  let k := (x-y).toNat
  have e : (k:ℤ) = x-y := by unfold k; omega
  have kb : k ≤ D^3 := by omega
  refine ⟨l*k,Nat.mul_pos lp (by omega : 0 < k),
    (Nat.mul_le_mul lb kb).trans_eq (by ring),?_⟩
  rw [mul_smul,← natCast_zsmul a k,e,sub_smul,smul_sub]
  have g := mul_le_mul_of_nonneg_left (norm_sub_le (l • (x • a)) (l • (y • a)))
    (Nat.cast_nonneg (α := ℝ) X)
  have d : 2*D ≤ D^4 := by
    apply le_trans _ (Nat.pow_le_pow_right u (by decide : 2 ≤ 4))
    rw [sq]
    exact Nat.mul_le_mul_right D (by omega)
  linarith [t x hx,t y hy,show 2*(D:ℝ) ≤ ↑(D^4) by exact_mod_cast d]

theorem weyl_inverse {d X B : ℕ} (hd : 0 < d) (hx : 0 < X) (hb : 8 ≤ B)
    {f : ℤ → Tor} {a : Tor} (top : TopDiff d f a)
    {l u : ℤ} (sub : Ico l u ⊆ segment X)
    (large : (X:ℝ) ≤ B*‖esum (Ico l u) f‖) : Minor X (B^(16^d)) a := by
  induction d generalizing B f a l u with
  | zero => omega
  | succ d ih =>
    have one : 1 ≤ B := by omega
    by_cases e : d = 0
    · subst d
      have b : B ≤ B^(16^1) := Nat.le_self_pow (by decide) _
      refine ⟨1,le_rfl,one.trans b,?_⟩
      rw [one_smul]
      calc
        _ ≤ B*‖esum (Ico l u) f‖*‖a‖ := mul_le_mul_of_nonneg_right large (norm_nonneg _)
        _ ≤ (B:ℝ) := by
          rw [mul_assoc]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (linear_bound top l u)
        _ ≤ _ := by exact_mod_cast b
    let D := (B^4)^(16^d)
    have e₁ : B^4 ≤ D := Nat.le_self_pow (by positivity) _
    have e₂ : 8 ≤ B^4 := hb.trans (Nat.le_self_pow (by decide) _)
    rw [show B^(16^(d+1)) = D^4 by unfold D; rw [← pow_mul,← pow_mul,pow_succ];ring]
    have g := many_shifts hx hb sub f large
    apply descend (e₂.trans e₁) (S := goodShifts X B (Ico l u) f)
      (filter_subset _ _) (g.trans_le (Nat.mul_le_mul_right _ e₁))
    intro h mh
    have t := (mem_filter.mp mh).2
    rw [TopDiff] at top
    rw [overlap_interval] at t
    have s : Ico (max l (l-h)) (min u (u-h)) ⊆ segment X := by
      rw [← overlap_interval]
      exact (filter_subset _ _).trans sub
    apply ih (by omega) e₂ (top h) s
    push_cast
    exact t
#print axioms weyl_inverse
end Folk
