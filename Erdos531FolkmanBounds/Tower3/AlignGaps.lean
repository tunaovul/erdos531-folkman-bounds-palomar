module

public import Erdos531FolkmanBounds.Tower3.AlignVertical

/-! Strengthen the inverse Weyl estimate by finding a second gap in a
prescribed range, using a progression of test translates. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {N D L J d : ℕ} {T : Finset ℤ}

theorem spaced_hits (sub : T ⊆ box N) (hl : 0 < L) (fit : L*J ≤ N)
    (many : 4*N+1 < T.card*J) :
    ∃ x ∈ T, ∃ y ∈ T, (L:ℤ) ≤ x-y ∧ x-y ≤ ↑(L*J : ℕ) := by
  by_contra! bad
  let f (p : ℤ × ℤ) := p.1 + (L:ℤ)*p.2
  have lim (i) (hi : i ∈ segment J) : 0 ≤ (L:ℤ)*i ∧ (L:ℤ)*i ≤ ↑(L*J : ℕ) := by
    rw [segment,mem_Ico] at hi
    rw [Nat.cast_mul]
    exact ⟨mul_nonneg (by omega) hi.1,mul_le_mul_of_nonneg_left hi.2.le (by omega)⟩
  have maps : Set.MapsTo f (↑(T ×ˢ segment J)) (↑(box (2*N))) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    have u := sub a
    have v := lim _ b
    simp only [box,mem_Icc,Finset.mem_coe,f] at u ⊢
    omega
  have one (x y i j : ℤ) (hx : x ∈ T) (hy : y ∈ T) (hi : i ∈ segment J)
      (hj : j ∈ segment J) (e : x + L*i = y + L*j) : j ≤ i := by
    by_contra! h
    have k := mul_le_mul_of_nonneg_left (by omega : i+1 ≤ j) (by omega : 0 ≤ (L:ℤ))
    rw [mul_add,mul_one] at k
    have g := bad x hx y hy (by omega)
    have u := lim _ hi
    have v := lim _ hj
    omega
  have inj : Set.InjOn f (↑(T ×ˢ segment J)) := by
    intro p hp q hq e
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    have eq := le_antisymm (one _ _ _ _ c a d b e.symm) (one _ _ _ _ a c b d e)
    unfold f at e
    rw [eq] at e
    exact Prod.ext (add_right_cancel e) eq
  have h := card_le_card_of_injOn f maps inj
  rw [card_product,segment_card,box_card] at h
  omega

theorem gap_pair (hd : 8 ≤ D) (big : D^16 ≤ N) (sub : T ⊆ box N) (pop : N < D^2*T.card) :
    ∃ k : ℕ, 0 < k ∧ k ≤ D^3 ∧
      (∃ x ∈ T, ∃ y ∈ T, (k:ℤ) = x-y) ∧
      ∃ t : ℕ, N ≤ t*D^7 ∧ t*D^2 ≤ N ∧ ∃ x ∈ T, ∃ y ∈ T, (t:ℤ) = x-y := by
  have pos : 0 < D := by omega
  have many : 4*N+1 < T.card * D^3 := by
    have u := Nat.mul_lt_mul_of_pos_left pop pos
    rw [show D*(D^2*T.card) = T.card*D^3 by ring] at u
    have j := Nat.mul_le_mul_right N hd
    have hn := (pow_pos pos 16).trans_le big
    omega
  have fit : D^3 ≤ N := (Nat.pow_le_pow_right pos (by decide : 3 ≤ 16)).trans big
  obtain ⟨x,hx,y,hy,lt,le⟩ := close_hits sub fit many
  refine ⟨(x-y).toNat,by omega,by omega,⟨x,hx,y,hy,by omega⟩,?_⟩
  let L := N / D^5
  have p : 0 < L := Nat.div_pos ((Nat.pow_le_pow_right pos (by decide : 5 ≤ 16)).trans big)
    (by positivity)
  have b : L*D^3*D^2 ≤ N := by
    rw [mul_assoc,← pow_add]
    exact Nat.div_mul_le_self _ _
  obtain ⟨u,hu,v,hv,g,h⟩ := spaced_hits sub p
    ((Nat.le_mul_of_pos_right (L*D^3) (pow_pos pos 2)).trans b) many
  let t := (u-v).toNat
  have tlo : L ≤ t := by unfold t; omega
  have thi : t ≤ L*D^3 := by unfold t; omega
  refine ⟨t,?_,(Nat.mul_le_mul_right _ thi).trans b,u,hu,v,hv,by unfold t; omega⟩
  have s : N < (L+1)*D^5 := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self L)
  have a : L+1 ≤ t*D^2 := by
    have u : 2 ≤ D^2 := (by omega : 2 ≤ D).trans (Nat.le_self_pow (by decide) _)
    exact (by omega : L+1 ≤ t*2).trans (Nat.mul_le_mul_left t u)
  exact s.le.trans ((Nat.mul_le_mul_right _ a).trans_eq (by rw [mul_assoc,← pow_add]))

#print axioms spaced_hits
#print axioms gap_pair
end Folk.Align
