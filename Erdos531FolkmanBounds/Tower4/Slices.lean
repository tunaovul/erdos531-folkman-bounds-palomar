module

public import Erdos531FolkmanBounds.Tower4.Exceptional

/-! REPORT7 §5.2 lines 253–260. Bound the exceptional sets in one
fixed distribution of the other slots. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def offsetFn (W : Plane) (N Q P : ℕ) (u : ℤ) := W.C N 4 1 (↑(Q*P:ℕ)*u)

structure Slices {α : Type} (μ : Law α) (W : α → Plane) (N Q P M : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1 / 2^30
  big : r⁻¹^(10^8:ℕ) ≤ N
  fit : StepFits Q P M N r
  diameter : (↑(Q*P:ℕ):ℝ)*M ≤ tol r * N
  gap : 100*r ≤ μ.ev (fun x => (W x).gap N)
  flat : ∀ i : TestKind, μ.ev (fun x => variance N (i.eval (W x) N)) ≤ 9*τr r
  offset : μ.ev (fun x => variance M (offsetFn (W x) N Q P)) ≤ τr r
  stable : ∀ L ∈ lengths N r, ∀ T ∈ lengths N r,
    μ.ev (fun x => (W x).mean 1 1 L T) ≤ μ.ev (fun x => (W x).mean 1 1 N N) + 10*τr r

namespace Slices
variable {α : Type} {μ : Law α} {W : α → Plane} {N Q P M : ℕ} {r : ℝ}
    (h : Slices μ W N Q P M r)
include h
theorem src : 0 < N := (length_fits h.pos h.small h.big (L := N) (by simp [lengths])).1
theorem dst : 0 < M := by
  have p := h.pos
  exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < r⁻¹^(10^8:ℕ)) h.fit.2.2.2)

theorem bad_test (i : TestKind) :
    μ.mass (fun x => r^(10^6:ℕ) < variance N (i.eval (W x) N)) ≤ r^2 := by
  have p := h.pos
  refine μ.markov (f := fun x => variance N (i.eval (W x) N)) (by positivity : 0 < r^(10^6:ℕ)) (fun x => variance_nn h.src _)
    (fun _ b => b.le) ((h.flat i).trans ?_)
  rw [← pow_add]
  unfold τr
  linarith [pow_gap p h.small (show 10^6+2 < 10^7 by decide),pow_pos p (10^7)]

omit h in
theorem rare_variance (p : 0 < r) (sm : r ≤ 1/2^30) (hm : 0 < M) (f : α → ℤ → ℂ)
    (avg : μ.ev (fun x => variance M (f x)) ≤ τr r) :
    μ.mass (fun x => r^30000 < variance M (f x)) ≤ r^2 := by
  refine μ.markov (f := fun x => variance M (f x)) (pow_pos p 30000)
    (fun x => variance_nn hm (f x)) (fun _ b => b.le) (avg.trans ?_)
  rw [← pow_add]
  unfold τr
  exact pow_le_pow_of_le_one p.le (by linarith) (by decide : 30000+2 ≤ 10^7)

theorem bad_offset :
    μ.mass (fun x => r^30000 < variance M (offsetFn (W x) N Q P)) ≤ r^2 :=
  rare_variance (μ := μ) (M := M) (r := r) h.pos h.small h.dst (fun x => offsetFn (W x) N Q P) h.offset

theorem bad_length (L : ℕ) (hl : L ∈ lengths N r) (T : ℕ) (ht : T ∈ lengths N r) :
    μ.mass (fun x => (W x).mean 1 1 N N + r^500 < (W x).mean 1 1 L T) ≤ r^2 := by
  have p := h.pos
  obtain ⟨l,a,_⟩ := length_fits p h.small h.big hl
  obtain ⟨t,b,_⟩ := length_fits p h.small h.big ht
  apply μ.markov (f := fun x => (W x).mean 1 1 L T - (W x).mean 1 1 N N + 4*r^1000)
    (by positivity : 0 < r^500)
  · intro x
    linarith [mean_contract (W x) h.src h.src l t (by positivity) a b]
  · intro x bad
    linarith [pow_pos p 1000]
  rw [Law.ev_add,Law.ev_sub,← pow_add]
  have s := h.stable L hl T ht
  unfold τr at s
  linarith [μ.ev_const (by positivity : 0 ≤ 4*r^1000),
    pow_gap p h.small (show 500+2 < 1000 by decide),
    pow_gap p h.small (show 500+2 < 10^7 by decide),
    pow_pos p 1000,pow_pos p (10^7)]

omit h in
theorem union_const {β : Type} (s : Finset β) (f : β → α → Prop) {b : ℝ}
    (a : ∀ i ∈ s, μ.mass (f i) ≤ b) :
    μ.mass (fun x => ∃ i ∈ s, f i x) ≤ s.card*b := by
  apply (μ.any_le s f).trans
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum a)

theorem many : r ≤ μ.mass (fun x => Gain (W x) N Q P M r) := by
  let A (x : α) := ∃ i ∈ (univ : Finset TestKind), r^(10^6:ℕ) < variance N (i.eval (W x) N)
  let B (x : α) := r^30000 < variance M (offsetFn (W x) N Q P)
  let C (x : α) := ∃ L ∈ lengths N r, ∃ T ∈ lengths N r,
    (W x).mean 1 1 N N + r^500 < (W x).mean 1 1 L T
  let G (x : α) := Gain (W x) N Q P M r
  have pa : μ.mass A ≤ 6*r^2 := by
    have a := union_const univ
      (fun i x => r^(10^6:ℕ) < variance N (TestKind.eval (W x) N i)) (fun i _ => h.bad_test i)
    rw [cardinal_tests,Nat.cast_ofNat] at a
    exact a
  have pc : μ.mass C ≤ 16*r^2 := by
    let d := lengths N r
    have c : (d.card:ℝ) ≤ 4 := by exact_mod_cast cardinal_lengths N r
    apply le_trans (b := d.card*(d.card*r^2))
    · apply union_const
      intro L hl
      exact union_const d _ (h.bad_length L hl)
    have a := pow_le_pow_left₀ (Nat.cast_nonneg _) c 2
    linarith [mul_le_mul_of_nonneg_right a (sq_nonneg r)]
  have p := h.pos
  have b : 100*r ≤ 10*r + μ.mass (fun x => A x ∨ B x ∨ C x ∨ G x) := by
    apply h.gap.trans
    apply μ.frequent (by positivity) (fun x => (W x).gap_le h.src)
    intro x large
    by_cases a : A x
    · exact Or.inl a
    by_cases b : B x
    · exact Or.inr (Or.inl b)
    by_cases c : C x
    · exact Or.inr (Or.inr (Or.inl c))
    refine Or.inr (Or.inr (Or.inr (slice_gain _ _ _ _ _ _ ?_ h.fit h.diameter
      (le_of_not_gt b))))
    exact tests_intro p h.small h.big (fun i => le_of_not_gt (fun bad =>
      a ⟨i,mem_univ _,bad⟩)) large.le
      (fun L hl T ht => le_of_not_gt (fun bad => c ⟨L,hl,T,ht,bad⟩))
  have t : μ.mass (fun x => A x ∨ B x ∨ C x ∨ G x) ≤
      6*r^2 + (r^2 + (16*r^2 + μ.mass G)) :=
    (μ.union_le A _).trans (add_le_add pa ((μ.union_le B _).trans
      (add_le_add h.bad_offset ((μ.union_le C G).trans (add_le_add pc le_rfl)))))
  change r ≤ μ.mass G
  nlinarith [h.small]

#print axioms many
end Slices
end Folk
