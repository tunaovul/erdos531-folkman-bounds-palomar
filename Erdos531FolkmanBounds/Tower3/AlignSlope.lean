module

public import Erdos531FolkmanBounds.Tower3.AlignLinear

/-! Obtain (12) at the actual y reconstructed from the second output index.
The pointwise certificate itself does not refer to either window. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Folk.Align

variable {k m H B R W s : ℕ} {ι : Type}

def Certified (F : Test k (m+1)) (hh : 0 < H) (R : ℕ) (y : Tup m) (A : Set Vertex) :=
  ∃ D, Certificate A D H R ((F.horizontal hh).μ y) (fun t => (F.block hh t).μ y)

theorem Certificate.line {A D : Set Vertex} {ν : Law Tor} {C : ℤ → Law Tor}
    {a : ℕ} (c : Certificate A D H R ν C) (g : Grid k m H B)
    (hk : 1 ≤ k) (hn : 200 ≤ g.T)
    (horiz : ∀ α, broad ν H R α → ‖g.q • α‖ ≤ 2/(g.T:ℝ)^2)
    (zero : ∀ z, broad (C 0) H R z → ‖(g.q^a) • z‖ ≤ 2/(g.T:ℝ)^2) :
    Line D g.q g.T a := by
  constructor
  · intro i hi
    have fit : g.q*i ≤ H :=
      (Nat.mul_le_mul ((pow_one _).symm.le.trans (Nat.pow_le_pow_right g.step hk)) hi).trans
        g.width
    exact c.lift _ fit fun α h => horizontal_small hn (horiz α h) hi
  · intro z hz
    exact zero z (c.offset (0,z) hz)
  · intro i x y z hx hy hz
    have e : (↑(g.q*i : ℕ) : ℤ) + g.q = ↑(g.q*(i+1) : ℕ) := by push_cast; ring
    exact zero _ (c.defect (↑(g.q*i : ℕ),x) hx (g.q,y) hy (↑(g.q*(i+1) : ℕ),z) hz e)

namespace Pair
variable (p : Pair k m H B) {F : ι → Test k (m+1)} {hh : 0 < H} {n : Tup m}
    {A : Set Vertex}

theorem directed (hk : 1 ≤ k) (hr : 0 < R) (hw : 5*R^2 < W)
    (big : 2*R ≤ p.g.T) (hn : 200 ≤ p.g.T) (hl : 16 ≤ p.h.T)
    (pre : prior (initial F hh) (slopes F hh) (tol W) p n) (j : ι)
    (cert : Certified (F j) hh R (p.g.atIndex (p.h.atIndex n)) A)
    (v w : Vertex) (hv : v ∈ A) (hw' : w ∈ A)
    {l : ℕ} (len : l ≤ 2*p.h.T.sqrt.sqrt) (dif : v.1-w.1 = ↑(p.grid.q*l : ℕ)) :
    ‖(p.grid.q^(F j).a) • (v.2-w.2)‖ ≤ 1/(p.h.T:ℝ) := by
  obtain ⟨D,hD⟩ := cert
  let y := p.g.atIndex (p.h.atIndex n)
  have a : (F j).a ≤ k := by have := (F j).budget; omega
  have horiz (α : Tor) (mα : broad (((F j).horizontal hh).μ y) H R α) :
      ‖p.g.q • α‖ ≤ 2/(p.g.T:ℝ)^2 := by
    have t := p.g.tight pre.1 hr hw big (j,true) mα
    change ‖(p.g.q^1) • α‖ ≤ _ at t
    rwa [pow_one] at t
  have zero (z : Tor) (hz : broad (((F j).block hh 0).μ y) H R z) :
      ‖(p.g.q^(F j).a) • z‖ ≤ 2/(p.g.T:ℝ)^2 :=
    p.g.tight pre.1 hr hw big (j,false) hz
  have line := hD.line p.g hk hn horiz zero
  have slope (β : Tor) (hβ : ((p.g.q:ℤ),β) ∈ D) :
      ‖(p.h.q^((F j).a+1)) • ((p.g.q^(F j).a) • β)‖ ≤ 1/(p.h.T:ℝ)^2 := by
    have rw' : R ≤ W := (by nlinarith : R ≤ 5*R^2).trans hw.le
    have hb := p.g.pushed a big rw' hr (hD.offset (p.g.q,β) hβ)
    exact pre.2 j _ hb
  have h := hD.diff v hv w hw'
  apply two_steps line p.h hk a hl slope len
  rw [show p.g.q * p.h.q = p.grid.q from rfl,← dif]
  exact h

theorem near (hk : 1 ≤ k) (hr : 0 < R) (hw : 5*R^2 < W)
    (big : 2*R ≤ p.g.T) (hn : 200 ≤ p.g.T) (hl : 16 ≤ p.h.T)
    (pre : prior (initial F hh) (slopes F hh) (tol W) p n) (j : ι)
    (d : ℤ) (cert : Certified (F j) hh R ((p.atD d).y n) A)
    {i l : ℤ} (hi : i ∈ box (p.atD d).V) (hl' : l ∈ box (p.atD d).V)
    {θ φ : Tor} (hθ : ((p.atD d).x i,θ) ∈ A) (hφ : ((p.atD d).x l,φ) ∈ A) :
    ‖((p.atD d).Q^(F j).a) • φ - ((p.atD d).Q^(F j).a) • θ‖ ≤ 1/((p.atD d).L:ℝ) := by
  change Certified (F j) hh R (p.grid.atIndex n) A at cert
  rw [grid,Grid.chain_at] at cert
  have aux (i l : ℤ) (hi : i ∈ box (p.atD d).V) (hl' : l ∈ box (p.atD d).V)
      (θ φ : Tor) (hiθ : ((p.atD d).x i,θ) ∈ A) (hlφ : ((p.atD d).x l,φ) ∈ A)
      (le : i ≤ l) : ‖(p.grid.q^(F j).a) • (φ-θ)‖ ≤ 1/(p.h.T:ℝ) := by
    have h : (l-i).toNat ≤ 2*p.h.T.sqrt.sqrt := by
      change i ∈ box p.h.T.sqrt.sqrt at hi
      change l ∈ box p.h.T.sqrt.sqrt at hl'
      rw [box,mem_Icc] at hi hl'
      omega
    apply p.directed hk hr hw big hn hl pre j cert _ _ hlφ hiθ h
    change (d + (p.grid.q:ℤ)*l) - (d + (p.grid.q:ℤ)*i) = _
    rw [Nat.cast_mul,Int.toNat_of_nonneg (sub_nonneg.mpr le)]
    ring
  rw [← smul_sub]
  rcases le_total i l with le|le
  · exact aux i l hi hl' θ φ hθ hφ le
  rw [← neg_sub θ,smul_neg,norm_neg]
  exact aux l i hl' hi φ θ hφ hθ le

#print axioms Certificate.line
#print axioms directed
#print axioms near
end Pair
end Folk.Align
