module

public import Erdos531FolkmanBounds.Tower4.NoStop

/-! REPORT7 §5.2. Lower arities pass through the first call directly.
Use n+2 faces per full input, with only one partner per displayed t. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {k n b d : ℕ}

def constantInput (hk : 1 ≤ k) (hd : 1 ≤ d) : Input k d where
  arity := 1
  pos := le_rfl
  dim := hd
  w _ := 1
  wpos _ := le_rfl
  budget := by simpa using hk
  W _ := 1
  bounded _ := (norm_one).le
  pd _ _ := admissible.one

def constantFace (h : n+2 ≤ k) : Face k n where
  wx := 1
  wt := 1
  wy _ := 1
  px := le_rfl
  pt := le_rfl
  py _ := le_rfl
  budget := by simpa [add_comm 2 n] using h
  W := (show SlotPD (fun _ : Tup (n+2) => (1:ℂ)) from fun _ _ => admissible.one).plane
  varies _ _ _ _ := admissible.one

theorem Input.prepare (F : Input k (n+2)) (h : n+2 ≤ k) :
    ∃ (G : Input k (n+1)) (Z : Fin (n+2) → Face k n),
      ∀ (q N : ℕ) (r η : ℝ), 0 < N → (↑(n+2:ℕ):ℝ)*(200*r) ≤ η →
      G.var q N ≤ η → (∀ i, ((Z i).zoom q).gap N ≤ 200*r) → F.var q N ≤ η := by
  by_cases a : F.arity ≤ n+1
  · exact ⟨F.lower a,fun _ => constantFace h,fun _ _ _ _ _ _ g _ => g⟩
  have e : F.arity = n+2 := by have := F.dim; omega
  refine ⟨constantInput (by omega) (by omega),fun i => F.face (F.axes e i),?_⟩
  intro q N r η hn small _ all
  by_contra! fail
  obtain ⟨i,bad⟩ := F.pick e q hn (small.trans_lt fail)
  exact bad.not_ge (all i)

abbrev Pairs (b n : ℕ) := Fin b × Fin (n+2)
abbrev FirstIdx (b n : ℕ) := Fin b ⊕ (Pairs b n × TestKind)

def firstList (G : Fin b → Input k (n+1)) (Z : Pairs b n → Face k n)
    {S : ℕ} (hs : 0 < S) : FirstIdx b n → Input k (n+1)
  | .inl i => G i
  | .inr (i,t) => (Z i).derived hs (some t)

theorem face_count (b n : ℕ) : Fintype.card (Pairs b n) = b*(n+2) := by simp [Pairs]

theorem first_count (b : ℕ) (h : n+2 ≤ k) :
    Fintype.card (FirstIdx b n) ≤ 100*b*k^2 := by
  have c : Fintype.card TestKind = 6 := cardinal_tests
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,face_count,c]
  have u : 1 + (n+2)*6 ≤ 100*k^2 := by nlinarith
  linarith [Nat.mul_le_mul_left b u]

theorem second_count (b : ℕ) (h : n+2 ≤ k) :
    Fintype.card (Pairs b n) ≤ 100*b*k^2 := by
  rw [face_count]
  have u : n+2 ≤ 100*k^2 := by nlinarith
  linarith [Nat.mul_le_mul_left b u]

theorem Flat.family (flat : Flat k d) {ι : Type} [Fintype ι] (G : ι → Input k d)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hb : 1 ≤ b) (size : Fintype.card ι ≤ b)
    {N : ℕ} {η : ℝ} (he : 0 < η) (small : η ≤ 1/2^20)
    (hn : 0 < N) (big : cost k d b η ^ 2 ≤ Real.logb 2 N) :
    ∃ p M : ℕ, Fits k p N M η ∧ (N:ℝ) ≤ (M:ℝ)^cost k d b η ∧ ∀ i, (G i).var p M ≤ η := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin b) by simpa using size)
  let T := Function.extend e G (fun _ => constantInput hk hd)
  obtain ⟨p,M,hp,hm,log,fit,good⟩ := flat b N η T hb he small big
  refine ⟨p,M,⟨hn,hm,hp,he.le,fit⟩,log,fun i => ?_⟩
  simpa only [T,e.injective.extend_apply] using good (e i)
#print axioms Input.prepare
#print axioms Flat.family
end Folk
