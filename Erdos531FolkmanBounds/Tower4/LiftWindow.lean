module

public import Erdos531FolkmanBounds.Tower4.Partition

/-! REPORT7 §6 line 309. Transport partitions from an index interval
to a window, with the same bias and short-part size. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def atWin (q y j : ℕ) := y+q*(j-1)
variable {q Z y H B : ℕ} {f : ℕ → ℝ} {v e : ℝ}

theorem atWin_inj (hq : 0 < q) (Z y : ℕ) : Set.InjOn (atWin q y) ↑(Icc 1 Z) := by
  intro i hi j hj eq
  have := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel eq)
  simp only [mem_coe,mem_Icc] at hi hj
  omega

theorem atWin_image (q Z y : ℕ) : (Icc 1 Z).image (atWin q y) = window q Z y := by
  ext i
  rw [window,mem_image,mem_image]
  simp only [mem_Icc,mem_range,atWin]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨j-1,by omega,rfl⟩
  rintro ⟨j,h,rfl⟩
  exact ⟨j+1,by omega,by simp⟩

theorem atWin_ap (hq : 0 < q) (y : ℕ) {A : Finset ℕ} (a : AP A)
    (sub : A ⊆ Icc 1 Z) : AP (A.image (atWin q y)) := by
  obtain ⟨x,d,l,p,hl,rfl⟩ := a
  have m : 1 ≤ x := (mem_Icc.mp (sub (mem_image.mpr ⟨0,mem_range.mpr hl,by simp⟩))).1
  refine ⟨atWin q y x,q*d,l,by positivity,hl,?_⟩
  rw [image_image]
  apply image_congr
  intro i _
  simp only [Function.comp_apply,atWin]
  rw [show x+d*i-1=x-1+d*i by omega]
  ring

theorem Quota.window (hq : 0 < q)
    (a : Quota H B (windowFn f q y Z) (Icc 1 Z) v e) :
    Quota H B f (Folk.window q Z y) v e := by
  obtain ⟨D,aps,cov,dis,val,err⟩ := a
  have sub (A) (m : A ∈ D) : A ⊆ Icc 1 Z := by
    rw [← cov]
    exact fun j h => mem_biUnion.mpr ⟨A,m,h⟩
  let g (A : Finset ℕ) := A.image (atWin q y)
  have inj := atWin_inj hq Z y
  have restr (A) (ma : A ∈ D) : Set.InjOn (atWin q y) ↑A := inj.mono (sub _ ma)
  have ig : Set.InjOn g ↑D := by
    intro A ma C mc eq
    have aux (S T) (ms : S ∈ D) (mt : T ∈ D) (st : g S = g T) : S ⊆ T := by
      intro i mi
      have h : atWin q y i ∈ g T := st ▸ (show atWin q y i ∈ g S from mem_image_of_mem _ mi)
      obtain ⟨j,mj,he⟩ := mem_image.mp h
      exact (inj (sub T mt mj) (sub S ms mi) he) ▸ mj
    exact Subset.antisymm (aux _ _ ma mc eq) (aux _ _ mc ma eq.symm)
  refine ⟨D.image g,?_,?_,?_,?_,?_⟩
  · intro A m
    obtain ⟨C,l,rfl⟩ := mem_image.mp m
    exact atWin_ap hq y (aps _ l) (sub C l)
  · rw [← atWin_image,← cov]
    ext j
    simp only [mem_biUnion,mem_image,id_eq,g]
    grind
  · intro A ma C mc ne
    obtain ⟨S,ms,rfl⟩ := mem_image.mp ma
    obtain ⟨T,mt,rfl⟩ := mem_image.mp mc
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,mi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,mj,eq⟩ := mem_image.mp hy
    have eq' : j = i := inj (sub T mt mj) (sub S ms mi) eq
    subst j
    exact disjoint_left.mp (dis ms mt (fun h => ne (congrArg g h))) mi mj
  · rw [sum_image ig]
    apply val.trans_eq
    apply sum_congr rfl
    intro A ma
    rw [reward,reward,show (g A).card = A.card from card_image_of_injOn (restr _ ma)]
    have b : ∑ i ∈ A, windowFn f q y Z i = ∑ j ∈ g A, f j := by
      rw [show g A = A.image (atWin q y) from rfl,sum_image (restr _ ma)]
      exact sum_congr rfl fun i mi => ite_eq_left (sub A ma mi)
    rw [b]
  rw [sum_image ig]
  apply le_trans _ err
  apply sum_le_sum
  intro A ma
  rw [discarded,discarded,show (g A).card = A.card from card_image_of_injOn (restr _ ma)]
#print axioms Quota.window
end Folk
