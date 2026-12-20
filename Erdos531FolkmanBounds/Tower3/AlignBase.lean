module

public import Erdos531FolkmanBounds.Tower3.AlignBaseSizes

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align


theorem zero (k : ℕ) : Alignment k 0 := by
  intro ι inst s W H F hk _ hs count hw big
  let U := X k s W
  let D := divisor k 0 s W
  have w : 0 < W := by omega
  have su : s*W ≤ U := (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(100*k^2)))
  have wu := (Nat.le_mul_of_pos_left W hs).trans su
  have hu : 100 ≤ U := by omega
  have pref : 2^(100*k^2) ≤ U := Nat.le_mul_of_pos_right _ (by positivity)
  have eu : 64^k ≤ U := by
    apply le_trans _ pref
    rw [show 64 = 2^6 by decide,← pow_mul]
    apply Nat.pow_le_pow_right (by decide); nlinarith
  have ku : k ≤ U := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right (by decide) (by nlinarith : k ≤ 100*k^2)).trans pref)
  have room : 2*((3*(U^8)^k*k+1)*10) ≤ D := by
    simpa only [D,divisor,pow_zero,mul_one] using base_room hk hu ku
  obtain ⟨T,lo,fit,lb⟩ := integer_window (by positivity) room big
  have ut : U ≤ T := (Nat.le_self_pow (by positivity : 2^(100*k^2)*(10^12)^0 ≠ 0) U).trans
    (Nat.lt_two_pow_self.le.trans lo)
  have ht : 3 ≤ T := by omega
  let y : Tup 0 := 0
  choose S size cover using fun i => centres ((F i).μ y) H w
  obtain ⟨q,qp,le,h⟩ := list_recur F S size count hu ku eu su
    (ut.trans (Nat.le_self_pow (by decide : 3 ≠ 0) T))
  have ub := base_upper le fit
  let g : Grid k 0 H D := ⟨0,q,T,qp,by omega,ub,lb⟩
  have ok (z : Tup 0) : Good F (1/W) g z := by
    rw [Subsingleton.elim z y]
    intro i ξ hξ
    obtain ⟨b,hb,near⟩ := cover i ξ hξ
    exact base_near ht qp ub (by simpa using (F i).budget) near (h i b hb)
  refine ⟨(fun f => f g),Draw.point g,?_,?_⟩
  · intro f _
    change g.mean f ≤ vecAv H f + 1/(W:ℝ)
    rw [Grid.mean,vec_zero,vec_zero,Subsingleton.elim (g.atIndex _) (fun _ => 0)]
    exact le_add_of_nonneg_right (by positivity)
  change g.mean _ ≤ _
  rw [Grid.mean,vec_zero,flag,ite_eq_right (not_not.mpr (ok _))]
  positivity

theorem alignment (k m : ℕ) : Alignment k m := from_zero (zero k)

#print axioms zero
#print axioms alignment
end Folk.Align
