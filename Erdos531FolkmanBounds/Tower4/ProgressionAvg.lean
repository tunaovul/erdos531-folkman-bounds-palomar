module

public import Erdos531FolkmanBounds.Tower4.ShortCS

/-! REPORT7 §7 lines 340–348. Normalized averages on progressions
and products of progressions. The top coordinate is appended last. -/

@[expose] public section

noncomputable section
open Finset
namespace Folk

variable {α : Type} {s : Finset α} {f g : α → ℝ} {a b : ℝ} {m : ℕ}

theorem avg_le (pos : s.Nonempty) (h : ∀ i ∈ s, f i ≤ a) : avg s f ≤ a :=
  (avg_mono h).trans_eq (avg_const pos a)
theorem le_avg (pos : s.Nonempty) (h : ∀ i ∈ s, a ≤ f i) : a ≤ avg s f :=
  (avg_const pos a).symm.le.trans (avg_mono h)
theorem avg_loss (pos : s.Nonempty) (h : ∀ i ∈ s, f i ≤ g i + a) :
    avg s f ≤ avg s g + a :=
  (avg_mono h).trans_eq (by rw [avg_add,avg_const pos])
theorem avg_congr (h : ∀ i ∈ s, f i = g i) : avg s f = avg s g :=
  congrArg (fun x : ℝ => x / s.card) (sum_congr rfl h)

def Prog.avgOn (P : Prog) (f : ℕ → ℝ) := avg (range P.len) (fun x => f (P.atIndex x))
def joint (P : Fin m → Prog) (f : (Fin m → ℕ) → ℝ) :=
  avg (domain P) (fun x => f (values P x))

theorem domain_snoc (P : Fin (m+1) → Prog) (g : (Fin (m+1) → ℕ) → ℝ) :
    (∑ x ∈ domain P, g x) = ∑ y ∈ domain (fun i => P i.castSucc),
      ∑ t ∈ range (P (Fin.last m)).len, g (Fin.snoc y t) := by
  let F (p : (Fin m → ℕ) × ℕ) : Fin (m+1) → ℕ := Fin.snoc p.1 p.2
  have inj : Function.Injective F := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    apply Prod.ext
    · exact funext fun i => by simpa [F] using congrFun h i.castSucc
    simpa [F] using congrFun h (Fin.last m)
  have eq : domain P = (domain (fun i => P i.castSucc) ×ˢ range (P (Fin.last m)).len).image F := by
    ext x
    simp only [domain,mem_image,mem_product,Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨(fun i => x i.castSucc,x (Fin.last m)),⟨fun i => h _,h _⟩,?_⟩
      funext i
      cases i using Fin.lastCases <;> simp [F]
    rintro ⟨⟨y,t⟩,⟨h,a⟩,rfl⟩ i
    cases i using Fin.lastCases with
    | last => simpa [F] using a
    | cast i => simpa [F] using h i
  rw [eq,sum_image inj.injOn,sum_product]

theorem joint_snoc (P : Fin (m+1) → Prog) (g : (Fin (m+1) → ℕ) → ℝ) :
    joint P g = joint (fun i => P i.castSucc) (fun y =>
      (P (Fin.last m)).avgOn fun t => g (Fin.snoc y t)) := by
  have e (y : Fin m → ℕ) (t : ℕ) :
      values P (Fin.snoc y t) = Fin.snoc (values (fun i => P i.castSucc) y)
        ((P (Fin.last m)).atIndex t) := by
    funext i
    cases i using Fin.lastCases <;> simp [values]
  rw [joint,avg,domain_snoc,domain_card,Fin.prod_univ_castSucc,Nat.cast_mul]
  simp only [joint,Prog.avgOn,avg,e,← sum_div,card_range,domain_card]
  rw [mul_comm (↑(∏ i : Fin m, (P i.castSucc).len) : ℝ),div_mul_eq_div_div]

theorem joint_zero (P : Fin 0 → Prog) (g : (Fin 0 → ℕ) → ℝ) : joint P g = g Fin.elim0 := by
  have e : domain P = {Fin.elim0} := by
    ext x
    rw [domain,Fintype.mem_piFinset,mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim _ _)
  rw [joint,avg,e,sum_singleton,card_singleton,Nat.cast_one,div_one]
  exact congrArg g (Subsingleton.elim _ _)

theorem Prog.nonempty (P : Prog) : (range P.len).Nonempty := nonempty_range_iff.mpr P.hl.ne'

theorem range_translate (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (L a : ℕ) :
    |(∑ i ∈ range L, f (i+a)) - ∑ i ∈ range L, f i| ≤ 2*a := by
  have e : ∑ i ∈ range L, f (i+a) = (∑ i ∈ range (a+L), f i) - ∑ i ∈ range a, f i := by
    rw [sum_range_add,add_sub_cancel_left]
    exact sum_congr rfl fun i _ => by rw [add_comm i]
  rw [e,add_comm a L,sum_range_add,
    show ∀ x y z : ℝ, x+y-z-x=y-z by intros; ring,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have u (i : ℕ) : |f (L+i)-f i| ≤ 2 := by
    linarith [abs_sub (f (L+i)) (f i),hf (L+i),hf i]
  exact (sum_le_sum (s := range a) fun i _ => u i).trans_eq (by simp [mul_comm])

theorem Prog.translate (P : Prog) (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) {z : ℕ}
    (div : P.step ∣ z) (cost : (z:ℝ) ≤ a * P.vol) :
    |P.avgOn (fun i => f (i+z)) - P.avgOn f| ≤ 2*a := by
  obtain ⟨t,rfl⟩ := div
  have hp := P.hd
  have hl := P.hl
  rw [vol,Nat.cast_mul,Nat.cast_mul,mul_left_comm] at cost
  have c := le_of_mul_le_mul_left cost (by positivity)
  have e (i : ℕ) : P.atIndex i + P.step*t = P.atIndex (i+t) := by
    simp only [atIndex,mul_add,add_assoc]
  simp only [avgOn,avg,card_range,e,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<P.len)]
  rw [div_le_iff₀ (by positivity)]
  exact (range_translate (fun i => f (P.atIndex i)) (fun _ => hf _) _ _).trans (by linarith)

#print axioms joint_snoc
#print axioms Prog.translate
end Folk
