module

public import Erdos531FolkmanBounds.Tower3.MomentProbability

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align


variable {m k a H : ℕ} {R : Fin m → Prog}

def liftN (x : Fin m → ℕ) : Tup m := fun i => x i

theorem joint_neg (R : Fin m → Prog) (f : (Fin m → ℕ) → ℝ) :
    joint R (fun x => -f x) = -joint R f := by simp [joint,avg,sum_neg_distrib,neg_div]

theorem transport (F : Tup m → ℝ) (hf : UnitTest F)
    (div : ∀ i, (R i).step ∣ a) (fit : ∀ i, (a:ℝ)*H ≤ eta k*(R i).vol)
    (z : Tup m) (hz : ∀ i, z i ∈ box H) :
    joint R (fun x => F (liftN x)) ≤ joint R (fun x => F (liftN x + mulTuple a z)) +
      4*m*eta k := by
  let u (i) := a*(z i).toNat
  let v (i) := a*(-z i).toNat
  have bounds (i) : (z i).toNat ≤ H ∧ (-z i).toNat ≤ H := by
    have t := mem_Icc.mp (hz i)
    omega
  have b (i) (j : ℕ) (l : j ≤ H) : ((a*j:ℕ):ℝ) ≤ eta k*(R i).vol :=
    (by exact_mod_cast Nat.mul_le_mul_left a l : ((a*j:ℕ):ℝ) ≤ (a:ℝ)*H).trans (fit i)
  have p := joint_lower R (fun x => -F (liftN x)) (fun x => by rw [abs_neg]; exact hf _) u
    (fun i => dvd_mul_of_dvd_left (div i) _) (fun i => b i _ (bounds i).1)
  rw [joint_neg,joint_neg] at p
  have q := joint_lower R (fun x => F (liftN x + mulTuple a z)) (fun x => hf _) v
    (fun i => dvd_mul_of_dvd_left (div i) _) (fun i => b i _ (bounds i).2)
  have e (x) : liftN (x+v) + mulTuple a z = liftN (x+u) := by
    funext i
    simp only [Pi.add_apply,liftN,Nat.cast_add,mulTuple,u,v,Nat.cast_mul]
    rw [add_assoc,← mul_add,show ((-z i).toNat:ℤ) + z i = (z i).toNat by omega]
  simp only [e] at q
  linarith only [p,q]

theorem smear (F : Tup m → ℝ) (hf : UnitTest F)
    (div : ∀ i, (R i).step ∣ a) (fit : ∀ i, (a:ℝ)*H ≤ eta k*(R i).vol)
    (hh : 0 < H) :
    joint R (fun x => F (liftN x)) ≤
      joint R (fun x => vecAv H fun z => F (liftN x + mulTuple a z)) + 4*m*eta k := by
  have b := vec_mono_box (N := H) (transport F hf div fit)
  rw [vec_const m hh,vec_add,vec_const m hh] at b
  unfold joint at b ⊢
  rw [vec_avg] at b
  exact b

variable {L : ℕ} [NeZero L] {f : ZMod L → ℝ}

theorem infrequent (hk : 2 ≤ k) (mk : m ≤ k) (h : Colour f) (ha : 0 < cycMean f)
    (div : ∀ i, (R i).step ∣ a) (fit : ∀ i, (a:ℝ)*H ≤ eta k*(R i).vol)
    (hh : 0 < H)
    (low : ∀ j, 0 < j → j ≤ m → raw f j a H (order k) < gain k j (cycMean f)) :
    joint R (fun x => failure k f (liftN x)) ≤ chance k m / 2 := by
  apply (smear (failure k f) (fun _ => flag_unit _) div fit hh).trans
  have u (v : Tup m) : vecAv H (fun z => failure k f (v+mulTuple a z)) < 1/(rare k:ℝ) := by
    by_contra! e
    obtain ⟨j,p,l,b⟩ := excess hk mk h ha hh a v e
    exact (low j p l).not_ge b
  apply (add_le_add (avg_le (domain_nonempty R)
    (fun i _ => (u (liftN (values R i))).le)) le_rfl).trans
  have t : 4*m*eta k ≤ 1/(rare k:ℝ) := by
    apply le_trans _ (eta_rare hk)
    have := eta_pos k
    gcongr
  linarith only [t,chance_large hk mk,show (0:ℝ) ≤ 1/(rare k:ℝ) by positivity]

#print axioms joint_neg
#print axioms transport
#print axioms smear
#print axioms infrequent
end Folk.Moment
