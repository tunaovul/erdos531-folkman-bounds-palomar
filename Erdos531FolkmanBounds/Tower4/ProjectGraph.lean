module

public import Erdos531FolkmanBounds.Tower4.Overlap
public import Erdos531FolkmanBounds.Tower4.Horizontal

/-! REPORT7 §3.2 line 148 and conclusion. -/

@[expose] public section

open Finset
namespace Folk

theorem pair_lower {W : Plane} {N L : ℕ} {r : ℝ} {P : Law Vertex}
    (t : Tests W N r) (res : Restricted W N r P) (hn : 0 < N) (eq : shrink N r 1000 = L)
    (hl : 100 ≤ L) {h : ℤ} (mh : h ∈ region L) : r^6 ≤ pairMass P L h := by
  have pos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hr := t.pos
  have sm := t.small
  let s := total P
  let err (x : ℤ) := |row P x - s*D L x|
  obtain ⟨S,size,inside⟩ := central_overlap hl mh
  have sub : S ⊆ box L := fun x hx => (inside x hx).1
  have close : ∑ x ∈ box L, err x ≤ r^150 := rows_close t res hn eq (by omega)
  have er₁ : ∑ x ∈ S, err x ≤ r^150 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans close
  have er₂ : ∑ x ∈ S, err (x-h) ≤ r^150 := by
    have i : Function.Injective (fun x : ℤ => x-h) := fun _ _ he => sub_left_inj.mp he
    rw [← sum_image i.injOn]
    apply le_trans _ close
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (inside y hy).2.1
  have p : ∑ x ∈ S, row P x * row P (x-h) ≤
      ∑ z ∈ P.supp, P.wt z * row P (z.1-h) := by
    rw [res.rows_sum hn eq (fun x => row P (x-h))]
    exact sum_le_sum_of_subset_of_nonneg sub fun x _ _ => mul_nonneg (row_nn _ _) (row_nn _ _)
  have c : r^2/200 ≤ 1 := by nlinarith [show r ≤ 1 by linarith]
  have lo (x) (b : 1/100 ≤ (L:ℝ)*D L x) : r^2/200 ≤ L*(s*D L x) := by
    have u : r^2/2 ≤ s := res.s_lower
    linarith [mul_le_mul u b (by norm_num) (total_nn P)]
  have est : (S.card:ℝ)*(r^2/200)^2 ≤ (L:ℝ)*pairMass P L h + L*(r^150 + r^150) := by
    calc
      _ = ∑ _x ∈ S, (r^2/200)^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, ((L:ℝ)^2 * (row P x * row P (x-h)) + L*(err x + err (x-h))) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨_,_,b,d⟩ := inside x hx
        have g := product_lower (mul_nonneg pos.le (row_nn P x))
          (mul_nonneg pos.le (row_nn P (x-h))) (by positivity) c (lo x b) (lo (x-h) d)
        rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos pos] at g
        unfold err
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
        apply add_le_add _ (mul_le_mul_of_nonneg_left (add_le_add er₁ er₂) pos.le)
        rw [pairMass,sq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p pos.le) pos.le
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_right size (sq_nonneg (r^2/200)),
    mul_le_mul_of_nonneg_left (overlap_cost hr sm) pos.le]

theorem projectGraph : ProjectGraph := by
  intro W N r P t res
  have hr := t.pos
  have sm := t.small
  obtain ⟨hl,_,fit,cost⟩ := scale_bounds hr sm (show 0 < 1000 by decide)
    (show 1000 < 10^8 by decide) t.large
  have hn : 0 < N := by omega
  have hL : 100 ≤ shrink N r 1000 := by
    have b := scale_lower hr sm (show 1000 < 10^8 by decide) t.large
    apply Nat.le_floor
    push_cast
    linarith
  refine ⟨vertical t res,horizontal t res hn rfl hl,?_⟩
  have em : ((box (19*shrink N r 1000/10)).filter
      (fun h => pairMass P (shrink N r 1000) h < r^6)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro h mh
    exact (mem_filter.mp mh).2.not_ge (pair_lower t res hn rfl hL (mem_filter.mp mh).1)
  rw [em,card_empty,Nat.cast_zero]
  positivity

theorem section3_of_restriction (restrict : RestrictGraph) : Section3 :=
  section3_of_graph restrict projectGraph
#print axioms projectGraph
#print axioms section3_of_restriction
end Folk
