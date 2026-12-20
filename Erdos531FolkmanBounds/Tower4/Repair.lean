module

public import Erdos531FolkmanBounds.Tower4.Interval

/-! REPORT7 §3.3, lines 163–169. Count bad columns of (6) before
choosing helpers. A fixed tolerance L/200 per column suffices. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

theorem box_card (L : ℕ) : (box L).card = 2*L+1 := by
  rw [box, Int.card_Icc]
  omega

def col (B : Finset (ℤ × ℤ)) (j : ℤ) : Finset ℤ :=
  (B.filter fun p => p.2 = j).image Prod.fst

theorem col_mem {B : Finset (ℤ × ℤ)} {i j : ℤ} (m : (i,j) ∈ B) : i ∈ col B j :=
  mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨m,rfl⟩, rfl⟩

theorem pruneCols (B : Finset (ℤ × ℤ)) (t : ℝ) :
    ∃ E : Finset ℤ, E.card * t ≤ (B.card : ℝ) ∧
      ∀ j ∉ E, ((col B j).card : ℝ) ≤ t ∨ col B j = ∅ := by
  let E := (B.image Prod.snd).filter fun j => t < ((col B j).card : ℝ)
  refine ⟨E, ?_, fun j h => ?_⟩
  · calc
      _ = ∑ _j ∈ E, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ E, ((B.filter fun p => p.2 = j).card : ℝ) := by
        refine sum_le_sum fun j hj => (mem_filter.mp hj).2.le.trans ?_
        exact_mod_cast (card_image_le (s := B.filter fun p => p.2 = j) (f := Prod.fst))
      _ ≤ B.card := by
        rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter B E Prod.snd]
        exact_mod_cast card_filter_le _ _
  · by_cases m : j ∈ B.image Prod.snd
    · exact Or.inl (le_of_not_gt fun e => h (mem_filter.mpr ⟨m,e⟩))
    right
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨p,hp,-⟩ := mem_image.mp ha
    exact m (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)

def shiftSet (S : Finset ℤ) (h : ℤ) := S.image fun x => x+h

theorem shift_card (S : Finset ℤ) (h : ℤ) : ((shiftSet S h).card : ℝ) ≤ S.card := by
  exact_mod_cast (card_image_le (s := S) (f := fun x => x+h))

theorem union_card (S T : Finset ℤ) : ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) := by
  exact_mod_cast card_union_le S T

theorem helper {L : ℕ} (S : Finset ℤ) (hs : 25 * (S.card : ℝ) < L) :
    ∃ v ∈ box (L/25), v ∉ S := by
  by_contra! h
  have h' : box (L/25) ⊆ S := fun v hv => h v hv
  have hc := card_le_card h'
  rw [box_card] at hc
  have : 25 * S.card < L := by exact_mod_cast hs
  omega

def AlmostAdd (β : ℤ → Tor) (L : ℕ) (ε : ℝ) (B : Finset (ℤ × ℤ)) : Prop :=
  ∀ i j, i ∈ box (19*L/10) → j ∈ box (19*L/10) → i+j ∈ box (19*L/10) →
    (i,j) ∉ B → ‖β i + β j - β (i+j)‖ ≤ ε

def GoodDiff (β : ℤ → Tor) (L : ℕ) (ε : ℝ) (h : ℤ) (c : Tor) (T : Finset ℤ) :=
  ∀ s, s ∈ box (18*L/10) → s+h ∈ box (18*L/10) → s ∉ T →
    ‖β (s+h) - β s - c‖ ≤ 2*ε

theorem chooseDiff {β : ℤ → Tor} {L : ℕ} {ε : ℝ} {B : Finset (ℤ × ℤ)}
    (ha : AlmostAdd β L ε B) {E : Finset ℤ} (hs : 100 * (E.card : ℝ) < L)
    (he : ∀ j ∉ E, ((col B j).card : ℝ) ≤ L/200) (h : ℤ) :
    ∃ c : Tor, ∃ T : Finset ℤ, (T.card : ℝ) ≤ L/100 ∧
      (h ∈ box L → GoodDiff β L ε h c T) := by
  obtain ⟨v,hv,hg⟩ := helper (L := L) (E ∪ shiftSet E (-h))
    (by linarith [union_card E (shiftSet E (-h)), shift_card E (-h)])
  have v₀ : v ∉ E := fun m => hg (mem_union_left _ m)
  have v₁ : v+h ∉ E := fun m => hg (mem_union_right _
    (mem_image.mpr ⟨v+h,m,by simp⟩))
  refine ⟨β (v+h) - β v, shiftSet (col B v ∪ col B (v+h)) v, ?_, ?_⟩
  · linarith [shift_card (col B v ∪ col B (v+h)) v,
      union_card (col B v) (col B (v+h)), he v v₀, he _ v₁]
  intro mh s ms msh good
  have g : s-v ∉ col B v ∪ col B (v+h) :=
    fun m => good (mem_image.mpr ⟨_,m,sub_add_cancel s v⟩)
  simp only [box, mem_Icc] at mh ms msh hv
  have m : s-v ∈ box (19*L/10) := by rw [box,mem_Icc]; omega
  have a := ha (s-v) v m (by rw [box,mem_Icc]; omega) (by rw [box,mem_Icc]; omega)
    (fun e => g (mem_union_left _ (col_mem e)))
  have b := ha (s-v) (v+h) m (by rw [box,mem_Icc]; omega) (by rw [box,mem_Icc]; omega)
    (fun e => g (mem_union_right _ (col_mem e)))
  rw [sub_add_cancel] at a
  rw [← add_assoc, sub_add_cancel] at b
  have t := (norm_sub_le _ _).trans (add_le_add a b)
  rw [two_mul]
  apply le_trans _ t
  apply le_of_eq
  congr 1
  abel

theorem repair {β : ℤ → Tor} {L : ℕ} {ε : ℝ} {B : Finset (ℤ × ℤ)}
    (ha : AlmostAdd β L ε B) {E : Finset ℤ} (hs : 100 * (E.card : ℝ) < L)
    (he : ∀ j ∉ E, ((col B j).card : ℝ) ≤ L/200) :
    ∃ γ : ℤ → Tor, DefectOn γ L (6*ε) ∧
      ∀ h ∈ box L, h ∉ E → ‖β h - γ h‖ ≤ 3*ε := by
  choose γ T ht hd using chooseDiff ha hs he
  have pos : (0 : ℝ) < L := by linarith [Nat.cast_nonneg (α := ℝ) E.card]
  refine ⟨γ, ?_, ?_⟩
  · intro i j mi mj mij
    obtain ⟨s, ms, good⟩ := helper (L := L) (T i ∪ shiftSet (T j) (-i) ∪ T (i+j))
      (by linarith [ht i, ht j, ht (i+j), shift_card (T j) (-i),
        union_card (T i) (shiftSet (T j) (-i)),
        union_card (T i ∪ shiftSet (T j) (-i)) (T (i+j))])
    simp only [mem_union, not_or] at good
    have si : s+i ∉ T j := fun m => good.1.2 (mem_image.mpr ⟨s+i,m,by simp⟩)
    have ms' : s ∈ box (18*L/10) := by simp only [box, mem_Icc] at *; omega
    have msi : s+i ∈ box (18*L/10) := by simp only [box, mem_Icc] at *; omega
    have msij : s+(i+j) ∈ box (18*L/10) := by simp only [box, mem_Icc] at *; omega
    have a := hd i mi s ms' msi good.1.1
    have b := hd j mj (s+i) msi (by rw [add_assoc]; exact msij) si
    have c := hd (i+j) mij s ms' msij good.2
    rw [add_assoc] at b
    have t := (norm_sub_le _ _).trans (add_le_add c ((norm_add_le _ _).trans (add_le_add a b)))
    rw [show 6*ε = 2*ε+(2*ε+2*ε) by ring]
    apply le_trans _ t
    apply le_of_eq
    congr 1
    abel
  · intro h mh good
    obtain ⟨s, ms, ok⟩ := helper (L := L) (T h ∪ col B h)
      (by linarith [ht h, he h good, union_card (T h) (col B h)])
    simp only [mem_union, not_or] at ok
    have a := hd h mh s (by simp only [box,mem_Icc] at *; omega)
      (by simp only [box,mem_Icc] at *; omega) ok.1
    have b := ha s h (by simp only [box,mem_Icc] at *; omega)
      (by simp only [box,mem_Icc] at *; omega) (by simp only [box,mem_Icc] at *; omega)
      (fun m => ok.2 (col_mem m))
    have t := (norm_add_le _ _).trans (add_le_add a b)
    rw [show 3*ε = 2*ε+ε by ring]
    apply le_trans _ t
    apply le_of_eq
    congr 1
    abel

/-- From the almost-everywhere (6) to the slope on the original interval. -/
theorem linearize {β : ℤ → Tor} {L : ℕ} (hL : 0 < L) {r e : ℝ}
    (hr : 0 < r) (small : r ≤ 1 / 2^30) (tiny : 192*e < 1)
    {B : Finset (ℤ × ℤ)} (card : (B.card : ℝ) ≤ r^70 * L^2)
    (ha : AlmostAdd β L (4*e) B) :
    ∃ a : Tor, ∃ E : Finset ℤ, (E.card : ℝ) ≤ r^60 * L ∧
      ∀ h ∈ box L, h ∉ E → ‖β h - h • a‖ ≤ 108*e := by
  have pos : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨E, hE, he⟩ := pruneCols B ((L : ℝ)/200)
  have unit : r ≤ 1 := by linarith
  have weak (n : ℕ) (hn : 1 ≤ n) : r^n ≤ r :=
    (pow_le_pow_of_le_one hr.le unit hn).trans (pow_one r).le
  have bound : (E.card : ℝ) ≤ r^60 * L := by
    apply le_of_mul_le_mul_right _ (show 0 < (L : ℝ)/200 by positivity)
    apply (hE.trans card).trans
    rw [show r^70 = r^60 * r^10 by ring]
    have hh : r^10 ≤ 1/200 := by linarith [weak 10 (by decide)]
    calc
      _ ≤ r^60 * (1/200) * (L:ℝ)^2 := by gcongr
      _ = _ := by ring
  have few : 100 * (E.card : ℝ) < L := by
    have hh : 100*r^60 < 1 := by linarith [weak 60 (by decide)]
    linarith [mul_lt_mul_of_pos_right hh pos]
  obtain ⟨γ,hγ,hβ⟩ := repair ha few (fun j hj =>
    (he j hj).elim id fun h => by rw [h,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨a,h⟩ := intervalStability hL (by linarith : 8*(6*(4*e)) < 1) γ hγ
  refine ⟨a,E,bound,fun i mi gi => ?_⟩
  have t := (norm_add_le _ _).trans (add_le_add (hβ i mi gi) (h i mi))
  rw [sub_add_sub_cancel] at t
  linarith
#print axioms linearize
end Folk
