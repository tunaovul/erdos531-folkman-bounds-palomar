module

public import Erdos531FolkmanBounds.Tower4.DiscreteDegree

/-! REPORT7 §5.1 line 239: differencing on an arbitrary subinterval.
Use ℤ, so a signed shift does not truncate the difference. -/

@[expose] public section

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Folk

def esum (s : Finset ℤ) (f : ℤ → Tor) := ∑ x ∈ s, phase (f x)
def overlap (s : Finset ℤ) (h : ℤ) := s.filter (fun x => x+h ∈ s)

theorem overlap_interval {l u : ℤ} (h : ℤ) :
    overlap (Ico l u) h = Ico (max l (l-h)) (min u (u-h)) := by
  ext i
  simp only [overlap,mem_filter,mem_Ico]
  omega

theorem overlap_sum (s : Finset ℤ) (h : ℤ) (f : ℤ → Tor) :
    ∑ p ∈ (s ×ˢ s).filter (fun p => diff p = h), phase (f p.1)*conj (phase (f p.2)) =
      esum (overlap s h) (delta f h) := by
  have eq : (s ×ˢ s).filter (fun p => diff p = h) =
      (overlap s h).image (fun i => (i+h,i)) := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_product,mem_image]
    simp only [overlap,mem_filter,diff,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a,b⟩,d⟩
      exact ⟨y,⟨b,by rw [show y+h=x by omega]; exact a⟩,by omega,rfl⟩
    rintro ⟨i,⟨a,b⟩,rfl,rfl⟩
    exact ⟨⟨b,a⟩,by omega⟩
  have inj : Function.Injective (fun i : ℤ => (i+h,i)) := fun _ _ e => congrArg Prod.snd e
  rw [eq,sum_image inj.injOn]
  simp [esum,delta,phase_sub]

theorem diff_sum {X : ℕ} {s : Finset ℤ} (sub : s ⊆ segment X) (f : ℤ → Tor) :
    ‖esum s f‖^2 ≤ ∑ h ∈ box X, ‖esum (overlap s h) (delta f h)‖ := by
  have eq : (∑ h ∈ box X, esum (overlap s h) (delta f h)) = esum s f * conj (esum s f) := by
    simp_rw [← overlap_sum]
    have maps : ∀ p ∈ s ×ˢ s, diff p ∈ box X := by
      intro p hp
      exact diff_in _ (mem_product.mpr ⟨sub (mem_product.mp hp).1,sub (mem_product.mp hp).2⟩)
    rw [sum_fiberwise_of_maps_to maps,sum_product,esum,map_sum,sum_mul]
    simp only [mul_sum]
  apply le_trans _ (norm_sum_le _ _)
  rw [eq,norm_mul,RCLike.norm_conj,sq]

theorem esum_le {X : ℕ} {s : Finset ℤ} (sub : s ⊆ segment X) (f : ℤ → Tor) :
    ‖esum s f‖ ≤ X := by
  apply (norm_sum_le _ _).trans
  have h := card_le_card sub
  rw [segment_card] at h
  simpa using (show (s.card:ℝ) ≤ X by exact_mod_cast h)

theorem linear_bound {f : ℤ → Tor} {a : Tor} (h : TopDiff 1 f a) (l u : ℤ) :
    ‖esum (Ico l u) f‖ * ‖a‖ ≤ 1 := by
  let n := (u-l).toNat
  have eq : Ico l u = (segment n).image (fun i => i+l) := by
    ext i
    simp only [segment,n,mem_image,mem_Ico]
    constructor
    · intro m
      exact ⟨i-l,by omega,by omega⟩
    rintro ⟨j,m,rfl⟩
    omega
  have t : esum (Ico l u) f = geom n a * phase (l • a + f 0) := by
    rw [esum,eq,sum_image (fun _ _ _ _ e => add_right_cancel e),geom,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [h.linear,add_smul,add_assoc,phase_add]
  have k := norm_sub_le (phase ((n:ℤ) • a)) 1
  rw [← geom_diff,norm_mul,phase_norm,norm_one] at k
  rw [t,norm_mul,phase_norm,mul_one]
  linarith [mul_le_mul_of_nonneg_left (phase_bounds a).1 (norm_nonneg (geom n a))]

def goodShifts (X B : ℕ) (s : Finset ℤ) (f : ℤ → Tor) :=
  (box X).filter fun h => (X:ℝ) ≤ B^4 * ‖esum (overlap s h) (delta f h)‖

theorem many_shifts {X B : ℕ} (hx : 0 < X) (hb : 8 ≤ B) {s : Finset ℤ}
    (sub : s ⊆ segment X) (f : ℤ → Tor) (large : (X:ℝ) ≤ B * ‖esum s f‖) :
    X < B^4 * (goodShifts X B s f).card := by
  let S := goodShifts X B s f
  let g h := ‖esum (overlap s h) (delta f h)‖
  have p : (0:ℝ) < X := by exact_mod_cast hx
  have q : (8:ℝ) ≤ B := by exact_mod_cast hb
  have upper : (B:ℝ)^4 * (∑ h ∈ box X, g h) ≤
      (2*X+1:ℝ)*X + S.card*((B:ℝ)^4*X) := by
    calc
      _ ≤ ∑ h ∈ box X, ((X:ℝ) + if h ∈ S then (B:ℝ)^4*X else 0) := by
        rw [mul_sum]
        apply sum_le_sum
        intro h mh
        split
        · have t : g h ≤ X := esum_le ((filter_subset _ _).trans sub) _
          exact (mul_le_mul_of_nonneg_left t (by positivity)).trans (le_add_of_nonneg_left p.le)
        next no =>
          rw [add_zero]
          exact le_of_not_ge (fun e => no (mem_filter.mpr ⟨mh,e⟩))
      _ = _ := by
        have eq : (box X).filter (· ∈ S) = S :=
          filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
        rw [sum_add_distrib,← sum_filter,eq,sum_const,sum_const,box_card,nsmul_eq_mul,nsmul_eq_mul]
        push_cast
        rfl
  have ll := pow_le_pow_left₀ p.le large 2
  rw [mul_pow] at ll
  have bound := mul_le_mul_of_nonneg_left
    (ll.trans (mul_le_mul_of_nonneg_left (diff_sum sub f) (sq_nonneg _))) (sq_nonneg (B:ℝ))
  have t : 64*(X:ℝ)^2 ≤ (B:ℝ)^4 * ∑ h ∈ box X, g h := by
    apply le_trans _ (le_of_eq (show (B:ℝ)^2 * (B^2 * ∑ h ∈ box X, g h) =
      (B:ℝ)^4 * ∑ h ∈ box X, g h by ring))
    apply le_trans _ bound
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  by_contra! no
  have no' : (B:ℝ)^4 * S.card ≤ X := by exact_mod_cast no
  have xp : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X from hx)
  nlinarith [mul_le_mul_of_nonneg_right no' p.le]
#print axioms many_shifts
end Folk
