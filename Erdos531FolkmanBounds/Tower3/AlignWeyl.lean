module

public import Erdos531FolkmanBounds.Tower3.AlignGaps

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align


theorem popular_power {d D X : ℕ} {S : Finset ℤ} (large : X < D*S.card)
    {a : Tor} (good : ∀ h ∈ S, Minor (X^d) D (h • a)) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ D ∧ ∃ T ⊆ S, X < D^2*T.card ∧
      ∀ h ∈ T, (X:ℝ)^d*‖l • (h • a)‖ ≤ D := by
  classical
  simp only [Minor,Nat.cast_pow] at good
  have ex (h : ℤ) : ∃ l : ℕ, h ∈ S → 1 ≤ l ∧ l ≤ D ∧ (X:ℝ)^d*‖l • (h • a)‖ ≤ D := by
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


theorem sharpen {d N D t k : ℕ} (hd : 8 ≤ D) (hn : 0 < N) (dd : 0 < d)
    (hk : k ≤ D^3) (ht : N ≤ t*D^7) (hs : t*D^2 ≤ N)
    (z : Tor) (u : (N:ℝ)^d*‖k • z‖ ≤ 2*D) (v : (N:ℝ)^d*‖t • z‖ ≤ 2*D) :
    (N:ℝ)^(d+1)*‖k • z‖ ≤ (D:ℝ)^16 := by
  have hD : (8:ℝ) ≤ D := by exact_mod_cast hd
  have hN : (0:ℝ) < N := by positivity
  have h : (t:ℝ)*‖k • z‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hN d)
    calc
      _ = (t:ℝ)*(N^d*‖k • z‖) := by ring
      _ ≤ (t:ℝ)*(2*D) := by gcongr
      _ ≤ t*(D:ℝ)^2*(1/2) := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      _ ≤ (N:ℝ)^d*(1/2) := by
        have b := hs.trans (Nat.le_self_pow dd.ne' N)
        gcongr
        exact_mod_cast b
  have eq := no_wrap (t:ℤ) (k • z) (by simpa using h)
  rw [Int.cast_natCast,abs_of_nonneg (by positivity),natCast_zsmul,smul_comm] at eq
  calc
    _ ≤ (t*D^7:ℝ)*N^d*‖k • z‖ := by
      rw [pow_succ']; gcongr; exact_mod_cast ht
    _ = (D:ℝ)^7*N^d*‖k • (t • z)‖ := by rw [eq]; ring
    _ ≤ (D:ℝ)^7*N^d*(k*‖t • z‖) := by gcongr; exact norm_nsmul_le
    _ = (D:ℝ)^7*k*(N^d*‖t • z‖) := by ring
    _ ≤ (D:ℝ)^7*D^3*(2*D) := by gcongr; exact_mod_cast hk
    _ ≤ (D:ℝ)^7*D^3*(D*D) := by gcongr; linarith
    _ = (D:ℝ)^12 := by ring
    _ ≤ _ := by gcongr <;> linarith

theorem descend_power {d D X : ℕ} (hd : 8 ≤ D) (dd : 0 < d) (big : D^16 ≤ X)
    {S : Finset ℤ} (sub : S ⊆ box X) (large : X < D*S.card)
    {a : Tor} (good : ∀ h ∈ S, Minor (X^d) D (h • a)) :
    Minor (X^(d+1)) (D^16) a := by
  obtain ⟨l,lp,lb,T,m,count,t⟩ := popular_power large good
  obtain ⟨k,kp,kb,u,r,lo,hi,v⟩ := gap_pair hd big (m.trans sub) count
  have hn := lt_of_lt_of_le (by positivity : 0 < D^16) big
  have b (j : ℕ) (e : ∃ x ∈ T, ∃ y ∈ T, (j:ℤ) = x-y) :
      (X:ℝ)^d*‖j • (l • a)‖ ≤ 2*D := by
    obtain ⟨x,hx,y,hy,eq⟩ := e
    rw [smul_comm,← natCast_zsmul a j,eq,sub_smul,smul_sub]
    have g := mul_le_mul_of_nonneg_left (norm_sub_le (l • (x • a)) (l • (y • a)))
      (by positivity : (0:ℝ) ≤ (X:ℝ)^d)
    linarith [t x hx,t y hy]
  refine ⟨k*l,Nat.mul_pos kp lp,(Nat.mul_le_mul kb lb).trans ?_,?_⟩
  · rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [mul_smul,Nat.cast_pow,Nat.cast_pow]
  exact sharpen hd hn dd kb lo hi (l • a) (b _ u) (b _ v)

theorem weyl_power {d X B : ℕ} (hd : 0 < d) (hx : 0 < X) (hb : 8 ≤ B)
    (big : B^(64^d) ≤ X) {f : ℤ → Tor} {a : Tor} (top : TopDiff d f a)
    {l u : ℤ} (sub : Ico l u ⊆ segment X)
    (large : (X:ℝ) ≤ B*‖esum (Ico l u) f‖) : Minor (X^d) (B^(64^d)) a := by
  induction d generalizing B f a l u with
  | zero => omega
  | succ d ih =>
    have one : 1 ≤ B := by omega
    by_cases e : d = 0
    · subst d
      have b : B ≤ B^(64^1) := Nat.le_self_pow (by decide) _
      refine ⟨1,le_rfl,one.trans b,?_⟩
      rw [one_smul,pow_one]
      calc
        _ ≤ B*‖esum (Ico l u) f‖*‖a‖ := mul_le_mul_of_nonneg_right large (norm_nonneg _)
        _ ≤ (B:ℝ) := by
          rw [mul_assoc]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (linear_bound top l u)
        _ ≤ _ := by exact_mod_cast b
    let D := (B^4)^(64^d)
    have e₁ : B^4 ≤ D := Nat.le_self_pow (by positivity) _
    have e₂ : 8 ≤ B^4 := hb.trans (Nat.le_self_pow (by decide) _)
    rw [show B^(64^(d+1)) = D^16 by unfold D; rw [← pow_mul,← pow_mul,pow_succ];ring] at big ⊢
    have g := many_shifts hx hb sub f large
    apply descend_power (e₂.trans e₁) (by omega) big (S := goodShifts X B (Ico l u) f)
      (filter_subset _ _) (g.trans_le (Nat.mul_le_mul_right _ e₁))
    intro h mh
    have t := (mem_filter.mp mh).2
    rw [TopDiff] at top
    rw [overlap_interval] at t
    have s : Ico (max l (l-h)) (min u (u-h)) ⊆ segment X := by
      rw [← overlap_interval]
      exact (filter_subset _ _).trans sub
    apply ih (by omega) e₂ ((Nat.le_self_pow (by decide : 16 ≠ 0) D).trans big) (top h) s
    push_cast
    exact t

#print axioms popular_power
#print axioms sharpen
#print axioms descend_power
#print axioms weyl_power
end Folk.Align
