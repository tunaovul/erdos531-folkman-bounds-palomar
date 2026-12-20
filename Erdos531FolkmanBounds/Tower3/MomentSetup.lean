module

public import Erdos531FolkmanBounds.Tower3.MomentStage

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Moment
open Folk.Align

variable {k m a H L : ℕ} {R : Fin m → Prog}

theorem eta_iff {x y : ℕ} : (x:ℝ) ≤ eta k*y ↔ Z₀ k*x ≤ y := by
  have z := Zpos k
  rw [eta,Align.tol,div_mul_eq_mul_div,one_mul,le_div_iff₀' (by positivity)]
  norm_cast

theorem short_fit (k L : ℕ) : 4*Z₀ k * short k L ≤ L := Nat.mul_div_le _ _

theorem short_le (k L : ℕ) : short k L ≤ L := Nat.div_le_self _ _

theorem short_old (hk : 2 ≤ k) (L : ℕ) : short k L ≤ lowerLen k L := by
  apply Nat.div_le_div_left (Nat.mul_le_mul_left _ (noise_margin hk))
  have := invEps_pos hk
  positivity

structure Setup (k a H : ℕ) (R : Fin m → Prog) (P : Prog) : Prop where
  chain : Nested k (stack (grow R P.hd) P)
  small : ∀ i j, j < (R i).len → ((R i).atIndex j:ℝ) ≤ eta k*P.len
  lead : 0 < a
  div : ∀ i, (R i).step ∣ a
  fit : ∀ i, (a:ℝ)*H ≤ eta k*(R i).vol
  width : (a:ℝ)*H ≤ eta k*P.len
  large : 2^fee k ≤ H
  restart : ∀ T : ℕ, 0 < T → H ≤ T^C k → P.len ≤ T^stageCost k m

theorem setup (hk : 2 ≤ k) (P : Prog)
    (inside : ∀ i, (R i).inside (short k P.len))
    (sizes : ∀ i, Lower k m P.len (R i).len)
    (chain : Nested k R) (j : Fin m) (first : ∀ i, j ≤ i) :
    Setup k (R j).step (noiseLen k (R j).len) R P := by
  have vol (i) : invU k k ^ 100 * (grow R P.hd i).vol ≤ P.vol :=
    scaled_vol P (R i) (fun x h => (inside i x h).trans (short_old hk _)) (sizes i).long
  have v : (R j).vol ≤ P.len := by
    have t := (R j).vol_bound (inside j) (sizes j).long
    have g := short_fit k P.len
    have u := Nat.mul_le_mul_right (short k P.len) (Zpos k)
    linarith
  have u : Z₀ k*((R j).step * noiseLen k (R j).len) ≤ (R j).vol := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  refine ⟨(chain.growing P.hd).append (fun _ => dvd_mul_right _ _) vol,?_,
    (R j).hd,(fun i => (chain.ordered hk j i (first i)).1),?_,?_,(sizes j).inverse,?_⟩
  · intro i l hl
    rw [eta_iff]
    apply (Nat.mul_le_mul_left _ (inside i l hl)).trans
    have t := short_fit k P.len
    rw [mul_assoc] at t
    omega
  · intro i
    rw [← Nat.cast_mul,eta_iff]
    exact u.trans (chain.ordered hk j i (first i)).2
  · rw [← Nat.cast_mul,eta_iff]; exact u.trans v
  intro T tp ht
  exact (sizes j).restart T tp (ht.trans (Nat.pow_le_pow_right tp
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)))

def Improved (k m : ℕ) (P : Prog) (g : ℕ → ℝ) :=
  ∃ Q : Prog, P.step ∣ Q.step ∧ (Q.vol:ℝ) ≤ eta k*P.vol ∧
    P.len ≤ Q.len ^ stageCost k m ∧ P.avgOn g + bump k < Q.avgOn g

theorem improve {P : Prog} {g : ℕ → ℝ} (hk : 2 ≤ k) (s : Setup k a H R P)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (peak : γ k ≤ P.avgOn g)
    {j : ℕ} (jk : j ≤ k) (high : gain k j (cycMean (profile P g)) ≤
      raw (profile P g) j a H (order k)) :
    Improved k m P g := by
  obtain ⟨y,b,T,bp,tp,_,width,inside,long,gain⟩ := increment hk (profile_colour P g hg)
    (peak.trans_eq (profile_mean P g).symm) s.lead s.width s.large jk high
  let Q : Prog := ⟨P.atIndex y,P.step*b,T,P.positive y,Nat.mul_pos P.hd bp,tp⟩
  refine ⟨Q,dvd_mul_right _ _,?_,s.restart T tp long,?_⟩
  · have t : (↑(b*T:ℕ):ℝ) ≤ eta k*P.len := (by exact_mod_cast width :
        (↑(b*T:ℕ):ℝ) ≤ ↑(a*H:ℕ)).trans (by rw [Nat.cast_mul]; exact s.width)
    change (↑(P.step*b*T:ℕ):ℝ) ≤ eta k * ↑(P.step*P.len:ℕ)
    rw [mul_assoc,Nat.cast_mul,Nat.cast_mul P.step P.len,mul_left_comm (eta k)]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  rw [profile_mean] at gain
  apply gain.trans_eq
  apply avg_congr
  intro i hi
  have h := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) bp
  rw [profile,ZMod.val_natCast_of_lt (by omega : y + b*i < P.len)]
  simp [Q,Prog.atIndex,mul_add,mul_assoc,add_assoc]

#print axioms eta_iff
#print axioms short_fit
#print axioms short_le
#print axioms short_old
#print axioms setup
#print axioms improve
end Folk.Moment
