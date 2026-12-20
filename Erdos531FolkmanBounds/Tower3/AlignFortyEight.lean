module

public import Erdos531FolkmanBounds.Tower3.AlignConvolution

/-! (9) with the auxiliary sum counted before translation.
Its support lies in 6A and its collision weight is at least r^15444/H. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

open scoped Pointwise
variable {H X₀ : ℕ} {r : ℝ} {S : Slice} {hh : 0 < H} {P : Law Vertex}

theorem collision_lower {A : Finset Vertex} {Q : Law Vertex} (hr : 0 < r)
    (h : 0 < H) (lo : r^3*H ≤ (A.card:ℝ)) (hi : ((A-A).card:ℝ) ≤ r⁻¹^810*H)
    (at_le : ∀ d ∈ A-A, r^810 ≤ H * atom Q d)
    {a b : Vertex} (ha : a ∈ 6 • A) (hb : b ∈ 6 • A) :
    r^15444 ≤ H * atom (differences (iid Q 6)) (a-b) := by
  have c : 0 < (A.card:ℝ) := lt_of_lt_of_le (by positivity) lo
  have size : (A.card:ℝ) ≤ ((A-A).card:ℝ) := by
    obtain ⟨z,hz⟩ := card_pos.mp (by exact_mod_cast c : 0 < A.card)
    exact_mod_cast card_le_card_of_injOn (s := A) (t := A-A) (fun x => x-z)
      (fun _ hx => sub_mem_sub hx hz) (fun _ _ _ _ e => sub_left_inj.mp e)
  have aux : ∑ _ ∈ A, r^810/(H:ℝ) ≤ 1 := by
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (size.trans hi) (by positivity : 0 ≤ r^810/(H:ℝ))).trans
    rw [inv_pow]
    exact le_of_eq (by field_simp)
  let M : Law Vertex := ⟨A,fun _ => r^810/(H:ℝ),fun _ _ => by positivity,aux⟩
  have mass : r^813 ≤ total M := by
    simp only [M,total,Law.mass,ite_true,sum_const,nsmul_eq_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ r^810/(H:ℝ)))
    rw [show r^813 = r^3*r^810 by rw [← pow_add]]
    exact le_of_eq (by field_simp)
  have reflect : Reflects M Q := by
    apply reflects_of_atoms
    intro u hu v hv
    exact (div_le_iff₀ (by positivity : (0:ℝ) < H)).mpr
      ((at_le _ (sub_mem_sub hu hv)).trans_eq (mul_comm _ _))
  have t := (reflect.collision 6 a b ha hb).trans
    (mul_le_mul_of_nonneg_right (six_bound hr h lo hi) (atom_nn _ _))
  have bnd := (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) mass 6) 2).trans t
  rw [← pow_mul,← pow_mul,inv_pow,mul_assoc,← mul_assoc, mul_assoc,inv_mul_eq_div,
    le_div_iff₀ (by positivity),← pow_add] at bnd
  exact bnd

def cluster (Q : Law Vertex) := differences (iid (differences (differences Q)) 6)

theorem cluster_lower (big : 2^30 ≤ X₀) (ret : S.Retained hh (rate X₀) P)
    {a b : Vertex} (ha : a ∈ 6 • roundedSet H P) (hb : b ∈ 6 • roundedSet H P) :
    rate X₀^15444 ≤ H * atom (cluster (edgeLaw S.base hh (cutoff X₀))) (a-b) :=
  collision_lower (rate_pos big) hh (rounded_lower ret (rate_pos big) (rate_small big))
    (rounded_difference big ret) (rounded_four big ret) ha hb

def Near (H : ℕ) (R : ℝ) (a b : Vertex) :=
  a.1 = b.1 ∧ H*‖a.2-b.2‖ ≤ R

theorem Near.add {u v a b : Vertex} {X Y : ℝ} (h : Near H X u a) (g : Near H Y v b) :
    Near H (X+Y) (u+v) (a+b) := by
  refine ⟨congrArg₂ (·+·) h.1 g.1,?_⟩
  simp only [Prod.snd_add]
  rw [add_sub_add_comm]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg H)).trans
  rw [mul_add]
  exact add_le_add h.2 g.2

theorem Near.sub {u v a b : Vertex} {X Y : ℝ} (h : Near H X u a) (g : Near H Y v b) :
    Near H (X+Y) (u-v) (a-b) := by
  refine ⟨congrArg₂ (·-·) h.1 g.1,?_⟩
  simp only [Prod.snd_sub]
  rw [sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg H)).trans
  rw [mul_add]
  exact add_le_add h.2 g.2

theorem snap_twice (hh : 0 < H) {v : Vertex} (hv : v ∈ twice P.supp) :
    ∃ a ∈ 2 • roundedSet H P, ∃ b ∈ 2 • roundedSet H P, Near H 2 v (a-b) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hv
  have pt (v : Vertex) : Near H (1/2) v (snap H v) := ⟨rfl,rounded_dist hh _⟩
  rw [two_nsmul]
  refine ⟨_,add_mem_add (mem_image_of_mem _ ha) (mem_image_of_mem _ hc),
          _,add_mem_add (mem_image_of_mem _ hb) (mem_image_of_mem _ hd),?_⟩
  rw [sub_add_sub_comm,show (2:ℝ) = (1/2+1/2)+(1/2+1/2) by norm_num]
  exact ((pt a).add (pt c)).sub ((pt b).add (pt d))

theorem snap_six (hh : 0 < H) {v w u : Vertex}
    (hv : v ∈ twice P.supp) (hw : w ∈ twice P.supp) (hu : u ∈ twice P.supp) :
    ∃ a ∈ 6 • roundedSet H P, ∃ b ∈ 6 • roundedSet H P, Near H 6 (v+w-u) (a-b) := by
  obtain ⟨a,ha,b,hb,x⟩ := snap_twice hh hv
  obtain ⟨c,hc,d,hd,y⟩ := snap_twice hh hw
  obtain ⟨e,he,f,hf,z⟩ := snap_twice hh hu
  rw [show 6 = 2+2+2 by decide,add_nsmul,add_nsmul]
  refine ⟨_,add_mem_add (add_mem_add ha hc) hf,_,add_mem_add (add_mem_add hb hd) he,?_⟩
  have t := (x.add y).sub z
  rw [show a-b+(c-d)-(e-f) = (a+c+f)-(b+d+e) by abel,
    show (2:ℝ)+2+2 = 6 by norm_num] at t
  exact t

#print axioms collision_lower
#print axioms cluster_lower
#print axioms Near.add
#print axioms Near.sub
#print axioms snap_twice
#print axioms snap_six
end Folk.Align
