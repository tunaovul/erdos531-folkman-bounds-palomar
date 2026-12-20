module

public import Erdos531FolkmanBounds.Tower3.MomentExcess

/-! Shrink the tail directions and open the remaining difference. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {L m H K a : ℕ} [NeZero L] {f : ZMod L → ℝ}

def face (f : ZMod L → ℝ) (a : ℕ) (x : Tup m) (z : ZMod L) :=
  vertices f (fun i => ((mulTuple a x i : ℤ) : ZMod L)) z

def inside (f : ZMod L → ℝ) (a H y : ℕ) (x : Tup m) :=
  avg (range H) fun i => face f a x ↑(y+a*i)

theorem corr_open (g : ZMod L → ℝ) (a H : ℕ) :
    av H (fun t => corr g ((a:ℤ)*t)) =
      avg (range L) fun y => (avg (range H) fun i => g ↑(y+a*i))^2 := by
  have eq (i j : ℕ) :
      corr g ((a:ℤ)*((i:ℤ)-j)) =
        cycMean fun z : ZMod L => g (z+(a:ZMod L)*j)*g (z+(a:ZMod L)*i) := by
    rw [corr,← cyc_shift _ ((a:ZMod L)*(j:ZMod L))]
    apply congrArg cycMean
    funext z
    push_cast
    rw [add_comm _ z,show z+(a:ZMod L)*j+a*(i-(j:ZMod L)) = z+a*i by ring]
  rw [triangle_endpoints]
  simp only [eq,cyc_range]
  simp_rw [avg_swap (range H) (range L)]
  simp only [Nat.cast_add,Nat.cast_mul]
  apply congrArg (avg _)
  funext y
  unfold avg
  rw [sq,div_mul_div_comm]
  simp only [← sum_div,div_div, sum_mul,mul_sum]

theorem open_slot (f : ZMod L → ℝ) (a H : ℕ) (x : Tup m) :
    av H (fun t => W f (mulTuple a (join t x))) =
      avg (range L) fun y => (inside f a H y x)^2 := by
  have e (t : ℤ) : mulTuple a (join t x) =
      join ((a:ℤ)*t) (mulTuple a x) := by
    funext i; cases i using Fin.cases <;> simp [mulTuple]
  simp only [e,W_join]
  exact corr_open (face f a x) a H

theorem vec_avg {α : Type} (S : Finset α) (K : ℕ) (g : Tup m → α → ℝ) :
    vecAv K (fun x => avg S (g x)) = avg S (fun y => vecAv K fun x => g x y) := by
  simp only [vecAv,avg,smul_eq_mul,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]

theorem shrink_tail (h : Colour f) (a : ℕ) (hh : 0 < H) (hk : 0 < K)
    {e : ℝ} (he : 0 ≤ e) (fit : (K:ℝ) ≤ e*H) :
    raw f (m+1) a H 1 ≤
      (avg (range L) fun y => vecAv K (fun x : Tup m => (inside f a H y x)^2)) + m*(2*e) := by
  have pd := power_pd (m := m+1) h a 1
  have le (t : ℤ) :
      vecAv H (fun x : Tup m => W f (mulTuple a (join t x))) ≤
      vecAv K (fun x : Tup m => W f (mulTuple a (join t x))) + m*(2*e) := by
    have u := vec_change (k := 1) hh hk (p := 1) le_rfl he (by simpa using fit)
      ((pd.tail t).real false) (fun _ => 1) (fun _ => le_rfl)
    simpa [moment,pow_one,Complex.ofReal_re,stretch_one] using u
  have v := av_loss hh le
  rw [vec_swap K H] at v
  simp_rw [open_slot] at v
  rw [vec_avg] at v
  rw [raw,vec_join]
  simpa only [pow_one] using v

#print axioms corr_open
#print axioms open_slot
#print axioms vec_avg
#print axioms shrink_tail
end Folk.Moment
