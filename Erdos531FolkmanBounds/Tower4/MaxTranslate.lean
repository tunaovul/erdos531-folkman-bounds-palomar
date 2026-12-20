module

public import Erdos531FolkmanBounds.Tower4.Perturb

/-! REPORT7 §7 lines 340–346. Maximizing translates, taking account
of both ends of the coloured interval. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

def colourInd (n : ℕ) (χ : ℕ → Bool) (c : Bool) (j : ℕ) : ℝ :=
  if j ∈ Icc 1 n ∧ χ j = c then 1 else 0

theorem colour_bounds (n : ℕ) (χ : ℕ → Bool) (c : Bool) (j : ℕ) :
    0 ≤ colourInd n χ c j ∧ colourInd n χ c j ≤ 1 := by
  unfold colourInd
  split <;> simp

theorem colour_abs (n : ℕ) (χ : ℕ → Bool) (c : Bool) (j : ℕ) :
    |colourInd n χ c j| ≤ 1 :=
  (abs_of_nonneg (colour_bounds _ _ _ _).1).le.trans (colour_bounds _ _ _ _).2

def Prog.inside (P : Prog) (n : ℕ) := ∀ i < P.len, P.atIndex i ≤ n
def Prog.shift (P : Prog) (t : ℕ) : Prog :=
  ⟨P.start+t,P.step,P.len,Nat.add_pos_left P.hs _,P.hd,P.hl⟩
theorem Prog.shift_avg (P : Prog) (f : ℕ → ℝ) (t : ℕ) :
    (P.shift t).avgOn f = P.avgOn (fun i => f (i+t)) := by
  simp only [avgOn,atIndex,shift,add_right_comm P.start t]

structure Peak (n : ℕ) (χ : ℕ → Bool) (c : Bool) (P : Prog) : Prop where
  inside : P.inside n
  best : ∀ Q : Prog, Q.step = P.step → Q.len = P.len →
    Q.avgOn (colourInd n χ c) ≤ P.avgOn (colourInd n χ c)

variable {n d L : ℕ} {χ : ℕ → Bool} {c : Bool}

def lineAvg (x d L : ℕ) (f : ℕ → ℝ) := avg (range L) fun i => f (x+d*i)

theorem slide_once {x : ℕ} (out : n < x+d*L) :
    lineAvg (x+d) d L (colourInd n χ c) ≤ lineAvg x d L (colourInd n χ c) := by
  let f i := colourInd n χ c (x+d*i)
  have h : (∑ i ∈ range L, f (i+1)) ≤ ∑ i ∈ range L, f i := by
    have a := sum_range_add f 1 L
    have z : f L = 0 := by
      simp [f,colourInd,mem_Icc,out.not_ge]
    rw [add_comm 1 L,sum_range_succ,z,sum_range_one] at a
    simp only [add_comm 1] at a
    linarith [show 0 ≤ f 0 from (colour_bounds _ _ _ _).1]
  unfold lineAvg avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [f,mul_add,mul_one,add_assoc,add_comm d] using h

theorem line_slide {x : ℕ} (p : 0 < x) (hd : 0 < d) (hl : 0 < L) (h : d*L ≤ n) :
    ∃ y ∈ Icc 1 n, (∀ i < L, y+d*i ≤ n) ∧
      lineAvg x d L (colourInd n χ c) ≤ lineAvg y d L (colourInd n χ c) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases a : ∀ i < L, x+d*i ≤ n
    · exact ⟨x,mem_Icc.mpr ⟨p,by simpa using a 0 hl⟩,a,le_rfl⟩
    push Not at a
    obtain ⟨i,lt,w⟩ := a
    have b := (Nat.mul_le_mul_left d (show i+1 ≤ L from lt)).trans h
    rw [mul_add,mul_one] at b
    have dx : d < x := by omega
    obtain ⟨y,u,v,g⟩ := ih (x-d) (by omega) (by omega)
    have t : n < x-d+d*L := by
      have r := Nat.mul_le_mul_left d (show i+1 ≤ L from lt)
      rw [mul_add,mul_one] at r
      omega
    have m := slide_once (χ := χ) (c := c) t
    rw [Nat.sub_add_cancel dx.le] at m
    exact ⟨y,u,v,m.trans g⟩

theorem peak_exists (χ : ℕ → Bool) (c : Bool) (hd : 0 < d) (hl : 0 < L) (h : d*L ≤ n) :
    ∃ P : Prog, P.step = d ∧ P.len = L ∧ Peak n χ c P := by
  let s := (Icc 1 n).filter fun x => ∀ i < L, x+d*i ≤ n
  have m : s.Nonempty := by
    obtain ⟨y,u,v,_⟩ := line_slide (χ := χ) (c := c) Nat.one_pos hd hl h
    exact ⟨y,mem_filter.mpr ⟨u,v⟩⟩
  obtain ⟨x,hx,maxx⟩ := exists_max_image s (fun x => lineAvg x d L (colourInd n χ c)) m
  obtain ⟨b,a⟩ := mem_filter.mp hx
  refine ⟨⟨x,d,L,(mem_Icc.mp b).1,hd,hl⟩,rfl,rfl,a,?_⟩
  intro Q hq eq
  obtain ⟨y,u,v,g⟩ := line_slide (χ := χ) (c := c) Q.hs hd hl h
  change lineAvg Q.start Q.step Q.len _ ≤ _
  rw [hq,eq]
  exact g.trans (maxx y (mem_filter.mpr ⟨u,v⟩))
#print axioms peak_exists
end Folk
